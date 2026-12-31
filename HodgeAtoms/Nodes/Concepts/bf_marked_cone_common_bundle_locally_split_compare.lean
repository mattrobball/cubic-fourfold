module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».section_elements_precomp.api
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_bundleComparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two objects of the total space of a bundle over one scheme are isomorphic when their
projections are isomorphic over the identity and the universal section corresponds. -/
theorem fibre_iso_of_bundleTotal_universal_eq
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) {r : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    {S : Scheme.{u}} (a b : V.total.toSchPseudofunctor.obj ⟨op S⟩)
    (θ : (Pseudofunctor.CoGrothendieck.map V.proj).obj
          (⟨S, a⟩ : V.total.toSchPseudofunctor.CoGrothendieck) ≅
        (Pseudofunctor.CoGrothendieck.map V.proj).obj
          (⟨S, b⟩ : V.total.toSchPseudofunctor.CoGrothendieck))
    (hθ : θ.hom.base = 𝟙 S)
    (hsec : V.universal.1 (op (⟨S, a⟩ : V.total.toSchPseudofunctor.CoGrothendieck)) =
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map θ.hom.op
        (V.universal.1 (op (⟨S, b⟩ : V.total.toSchPseudofunctor.CoGrothendieck)))) :
    Nonempty (a ≅ b) := by
  have hrep := V.represents
  rw [sectionElementsPrecomp_def] at hrep
  let Q : V.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).Elements :=
    { obj := fun y => (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).elementsMk
        ((Pseudofunctor.CoGrothendieck.map V.proj).op.obj y) (V.universal.1 y)
      map := fun f => Functor.Elements.homMk ((Pseudofunctor.CoGrothendieck.map V.proj).op.map f)
        (V.universal.2 f) }
  have : Q.IsEquivalence := hrep
  have hfull : ∀ (s t : V.total.toSchPseudofunctor.CoGrothendieck)
      (e : (Pseudofunctor.CoGrothendieck.map V.proj).obj s ⟶
        (Pseudofunctor.CoGrothendieck.map V.proj).obj t)
      (_ : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map e.op
        (V.universal.1 (op t)) = V.universal.1 (op s)),
      ∃ k : s ⟶ t, (Pseudofunctor.CoGrothendieck.map V.proj).map k = e := by
    intro s t e he
    let G : Q.obj (op t) ⟶ Q.obj (op s) := Functor.Elements.homMk e.op he
    obtain ⟨k, hk⟩ := Q.map_surjective G
    exact ⟨k.unop, congrArg (fun m => m.hom.unop) hk⟩
  obtain ⟨k, hk⟩ := hfull _ _ θ.hom hsec.symm
  have hkbase : k.base = 𝟙 S := by
    have hbase := congrArg Pseudofunctor.CoGrothendieck.Hom.base hk
    exact hbase.trans hθ
  obtain ⟨φ, u⟩ := k
  obtain rfl : φ = 𝟙 S := hkbase
  have hu : IsIso u := (V.total.isGroupoid S).all_isIso u
  exact ⟨@asIso _ _ _ _ u hu ≪≫
    (Cat.Hom.toNatIso (V.total.toSchPseudofunctor.mapId ⟨op S⟩)).app b⟩

/-- Isomorphisms of strong transformations out of a representable stack are detected by their
value on the identity object via the 2-Yoneda equivalence. -/
theorem exists_iso_of_yonedaEquiv_iso {S : Scheme.{u}} {X : StackInGroupoids.{u}}
    (a b : StackInGroupoids.Hom (schemeStack S) X)
    (e : (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv S X).functor.obj a ≅
      (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv S X).functor.obj b) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack S).toSchPseudofunctor) (G := X.toSchPseudofunctor)) a b) := by
  let E := TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv S X
  exact ⟨E.unitIso.app a ≪≫ E.inverse.mapIso e ≪≫ (E.unitIso.app b).symm⟩

end HodgeAtoms.Stack
