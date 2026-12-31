module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
import StacksFrontier.Homology.Ext.MapExactFunctorTransport
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits CategoryTheory.Abelian Opposite

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false

set_option linter.style.haveILetI false in
/-- The comparison from étale cohomology of an abelian sheaf on an algebraic space to the
cohomology on the dense scheme charts is bijective. -/
theorem restrictEtaleCohomologyToSchemeCharts_bijective
    (X : AlgSpace.{u})
    (F : Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor) AddCommGrpCat.{u + 1})
    (n : ℕ) :
    Function.Bijective (restrictEtaleCohomologyToSchemeCharts X F n) := by
  let S := (ofAlgSpace X).toSchPseudofunctor
  let J := schemeObjectSite S
  let K := etaleTopology S
  let G := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
  letI := schemeChartsDense X
  let A := AddCommGrpCat.{u + 1}
  let R := G.sheafPushforwardContinuous A J K
  let Z : A := .of (ULift.{u + 1} ℤ)
  let κ : (constantSheaf J A).obj Z ≅ R.obj ((constantSheaf K A).obj Z) :=
    (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G A).app
      ((Functor.const _).obj Z)
  letI : HasExt.{u + 1} (Sheaf K A) := hasExt_of_enoughInjectives _
  letI : HasExt.{u + 1} (Sheaf J A) := hasExt_of_enoughInjectives _
  haveI hf : R.Additive := R.additive_of_preserves_binary_products
  let e := R.asEquivalence
  haveI hef : e.functor.Additive := hf
  haveI hfl : PreservesFiniteLimits e.functor := ⟨fun _ _ _ => inferInstance⟩
  haveI hfc : PreservesFiniteColimits e.functor := ⟨fun _ _ _ => inferInstance⟩
  haveI hei : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  haveI hli : PreservesFiniteLimits e.inverse := ⟨fun _ _ _ => inferInstance⟩
  haveI hci : PreservesFiniteColimits e.inverse := ⟨fun _ _ _ => inferInstance⟩
  haveI : IsIso κ.hom := κ.isIso_hom
  have hb : Function.Bijective (fun x : Ext.{u + 1} ((constantSheaf K A).obj Z) F n =>
      x.mapExactFunctor e.functor) :=
    Stacks.Homology.bijective_mapExactFunctor_of_equivalence e ((constantSheaf K A).obj Z) F n
  have hκb := Stacks.ExtAdjunction.precomp_mk₀_bijective_of_isIso (Z := R.obj F) κ.hom n
  have hpull : Function.Bijective (Sheaf.H.pullback R κ.hom F n) := by
    have h1 : ∀ x : Sheaf.H F n, Sheaf.H.pullback R κ.hom F n x =
        (Ext.mk₀ κ.hom).comp (x.mapExactFunctor R) (zero_add n) :=
      fun x => Sheaf.H.pullback_apply R κ.hom x
    rw [show (⇑(Sheaf.H.pullback R κ.hom F n)) =
        fun x => (Ext.mk₀ κ.hom).comp (x.mapExactFunctor R) (zero_add n) from funext h1]
    exact hκb.comp hb
  exact hpull

end HodgeAtoms.Stack
