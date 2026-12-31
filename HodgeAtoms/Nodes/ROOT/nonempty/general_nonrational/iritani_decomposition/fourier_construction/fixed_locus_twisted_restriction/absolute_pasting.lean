module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)


set_option backward.isDefEq.respectTransparency false


attribute [local instance] smallEtaleHasDerivedCategory

/-- Pasting the fixed inclusion and the ordering cover over a scheme, for any
chosen composite cell and any arrow to the ambient cotangent complex. -/
theorem bigJFixed_absolute_pasting
    {S : Scheme.{0}} {M F Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hF : IsDeligneMumford F) (hQ : IsDeligneMumford Q)
    (hB : IsAlgebraicStack (schemeStack S))
    {f : St M ⟶ St (schemeStack S)} {z : St F ⟶ St (schemeStack S)}
    {p : St Q ⟶ St (schemeStack S)}
    (i : St F ⟶ St M) (l : St Q ⟶ St F)
    (a : i ≫ f ≅ z ≫ 𝟙 (St (schemeStack S)))
    (e : l ≫ z ≅ p ≫ 𝟙 (St (schemeStack S)))
    (t : (l ≫ i) ≫ f ≅ p ≫ 𝟙 (St (schemeStack S)))
    (A : RelativeDmCotangentPresentation f) (C : RelativeDmCotangentPresentation z)
    (P : RelativeDmCotangentPresentation p)
    {J : DerivedCategory (DifferentialStackModules M)} (φ : J ⟶ A.cotangentObject hM hB) :
    let b := 𝟙 (St (schemeStack S))
    let δ := (RelativeDmCotangentDescent hM hF hB hB f z i b a A C).val
    let ν := (RelativeDmCotangentDescent hF hQ hB hB z p l b e C P).val
    let n := (RelativeDmCotangentDescent hM hQ hB hB f p (l ≫ i) b t A P).val
    (dmStackDerivedPullback (l ≫ i) hM hQ).map φ ≫ n =
      (dmDerivedPullbackCompIso i l hM hF hQ).hom.app J ≫
      (dmStackDerivedPullback l hF hQ).map ((dmStackDerivedPullback i hM hF).map φ ≫ δ) ≫ ν := by
  intro b δ ν n
  let w : (l ≫ i) ≫ f ≅ p ≫ (b ≫ b) :=
    Bicategory.associator l i f ≪≫ Bicategory.whiskerLeftIso l a ≪≫
      (Bicategory.associator l z b).symm ≪≫ Bicategory.whiskerRightIso e b ≪≫
      Bicategory.associator p b b
  have hb := relativeDmCotangentDescent_val_congr_bottom (l ≫ i) (b ≫ b) w A P hM hQ hB hB
    (β := Bicategory.leftUnitor b) (e' := t) (iso_to_schemeStack_eq (S := Q) (T := S) _ _)
  let γ := dmDerivedPullbackCompIso i l hM hF hQ
  have hp : n = γ.hom.app (A.cotangentObject hM hB) ≫
      (dmStackDerivedPullback l hF hQ).map δ ≫ ν :=
    hb.symm.trans (relativeDmCotangentDescent_comp hM hF hQ hB hB hB
      (g := i) (h := b) (g' := l) (h' := b) (e := a) (e' := e) A C P)
  rw [hp, Functor.map_comp, Category.assoc, ← Category.assoc]
  exact congrArg (fun m => m ≫ (dmStackDerivedPullback l hF hQ).map δ ≫ ν) (γ.hom.naturality φ)
    |>.trans (Category.assoc _ _ _)

end HodgeAtoms.Stack
