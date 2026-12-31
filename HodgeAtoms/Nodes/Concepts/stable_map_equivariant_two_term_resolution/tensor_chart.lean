module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import StacksFrontier.CategoryTheory.Sites.Cohomology.LocalQuasiIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantRingBridge

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms

universe v

set_option backward.isDefEq.respectTransparency false in
/-- A map out of the sheaf tensor product is invertible if the induced map from
the sectionwise tensor product is invertible on a covering class of charts. -/
theorem isIsoOfTensorChart {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{v})]
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (R : Sheaf J CommRingCat.{v}) (A B N : SheafOfModules.{v} (ringCatSheaf R))
    (m : A ⊗ B ⟶ N) {W : C → Prop} (hW : Stacks.Sites.CoversByProperty W J)
    (h : ∀ V, W V → IsIso (((PresheafOfModules.toPresheaf (ringCatSheaf R).obj).map
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) A B ≫ m.val)).app (op V))) :
    IsIso m := by
  let G := SheafOfModules.forget (ringCatSheaf R)
  let L := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  let adj : L ⊣ G := TauCeti.SheafOfModules.sheafificationForgetAdjunction R
  let u := Functor.LaxMonoidal.μ G A B ≫ G.map m
  have hinj := Stacks.Sites.isLocallyInjective_of_isIso_app hW
    ((PresheafOfModules.toPresheaf (ringCatSheaf R).obj).map u) h
  have hsurj := Stacks.Sites.isLocallySurjective_of_isIso_app hW
    ((PresheafOfModules.toPresheaf (ringCatSheaf R).obj).map u) h
  have hsh : IsIso (L.map u) :=
    Stacks.PresheafOfModules.isIso_sheafification_map (𝟙 (ringCatSheaf R).obj) u
  let i := A.tensorUnderlyingIso B
  have e : adj.homEquiv _ N (i.inv ≫ m) = u := by
    rw [adj.homEquiv_unit, G.map_comp]
    have hu : Functor.LaxMonoidal.μ G A B ≫ G.map i.hom = adj.unit.app (A.val ⊗ B.val) :=
      TauCeti.SheafOfModules.forget_μ_comp_tensorUnderlyingIso_hom R A B
    rw [← hu, Category.assoc, ← G.map_comp_assoc, i.hom_inv_id, G.map_id, Category.id_comp]
  have e' := (adj.homEquiv _ N).eq_symm_apply.mpr e
  have ecomp : i.inv ≫ m = L.map u ≫ adj.counit.app N := e'.trans (adj.homEquiv_counit _ _ u)
  have hc : IsIso (adj.counit.app N) := by
    dsimp only [adj]
    rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app]
    infer_instance
  have : IsIso (i.inv ≫ m) := by
    rw [ecomp]
    exact IsIso.comp_isIso' hsh hc
  exact IsIso.of_isIso_comp_left i.inv m

end HodgeAtoms
