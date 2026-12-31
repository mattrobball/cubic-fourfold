module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

@[blueprint "dual_tensor_iso_from_finite_local_bases"]
theorem isIso_dualTensorIhom_of_finite_local_bases
    (M : SheafOfModules.{u} (ringCatSheaf R))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M)
    (q : M.LocalGeneratorsData.{u}) (hq : q.IsLocallyFreeData) (hqf : q.IsFiniteType) :
    IsIso (TauCeti.dualTensorIhom M) := by
  -- The monoidal and closed structures on sheaves of modules over the slice site `J.over X`:
  -- instance search cannot see through `ringCatSheaf`, so we provide them by hand, exactly as
  -- the Tau Ceti files working over slices do (`let`, so the values stay definitional).
  let hmono : ∀ X : C, MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
    fun X => TauCeti.SheafOfModules.monoidalCategory (R.over X)
  let hcl : ∀ X : C, MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
    fun X => TauCeti.SheafOfModules.monoidalClosed (R.over X)
  -- Step 1: on each chart `q.X i` of the given local bases, `M` is finite free (the generators
  -- form a basis, with finitely many elements), so the dual-tensor comparison of the restricted
  -- module `M.over (q.X i)` is invertible.
  have hloc : ∀ i : q.I, IsIso (TauCeti.dualTensorIhom (M.over (q.X i))) := fun i => by
    have hiso : IsIso (q.generators i).π := hq.isIso i
    have hfin : Finite (q.generators i).I := (hqf.isFiniteType i).finite
    exact @SheafOfModules.GeneratingSections.isIso_dualTensorIhom _ _ _ _ _ _
      (R.over (q.X i)) (M.over (q.X i)) (q.generators i) hiso hfin
  -- Step 2: invertibility of the comparison is checked componentwise, then locally on the cover.
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z
  refine SheafOfModules.isIso_of_coversTop q.coversTop fun i => ?_
  -- Step 3: the internal Hom comparison of the restriction to the chart is invertible for
  -- every module (restriction to a slice commutes with internal Hom).
  have hcomp : IsIso ((SheafOfModules.overFunctor (ringCatSheaf R) (q.X i)).ihomComparison M) := by
    rw [← SheafOfModules.overIhomComparison_def]
    infer_instance
  -- Step 4: the image of the comparison under the restriction functor is invertible, hence so is
  -- the comparison itself on the chart.
  exact Functor.isIso_map_dualTensorIhom_app
    (SheafOfModules.overFunctor (ringCatSheaf R) (q.X i)) M Z

end HodgeAtoms
