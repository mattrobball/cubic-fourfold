module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.line_map_iso

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A map of finite locally free modules that is an isomorphism at every test object gives an
isomorphism of the underlying modules. -/
theorem stackFiniteLocallyFree_carrierIso_of_isIso {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z} (φ : M₀.carrier ⟶ M₁.carrier)
    (h : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      IsIso (stackFiniteLocallyFree_pullbackHom φ y)) :
    Nonempty (M₀.carrier ≅ M₁.carrier) := by
  obtain ⟨e, -⟩ := stackFiniteLocallyFree_carrierIso_of_pullbackIso (M₀ := M₀) (M₁ := M₁)
    (fun y => @asIso _ _ _ _ (stackFiniteLocallyFree_pullbackHom φ y) (h y))
    (fun f => Iso.ext (stackFiniteLocallyFree_pullbackHom_trans φ f))
  exact ⟨e⟩

/-- Let `b` be a map of rank-one modules on a stack and `T` a closed substack containing every
field-valued point at which `b` vanishes. Then `b` is an isomorphism at every object of the
open complement of `T`. -/
theorem stackFiniteLocallyFree_isIso_of_openComplementObjects {Z : StackInGroupoids.{u}}
    (T : ClosedSubstack Z) {A B : StackFiniteLocallyFreeModule Z}
    (hA : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = 1)
    (hB : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = 1)
    (b : A.carrier ⟶ B.carrier)
    (h : ∀ (K : Type u) [Field K]
      (x : Z.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      stackFiniteLocallyFree_pullbackHom b ⟨Spec (CommRingCat.of K), x⟩ = 0 →
        T.objects.prop ⟨op (Spec (CommRingCat.of K))⟩ x)
    (y : Z.toSchPseudofunctor.CoGrothendieck)
    (hy : (T.openComplementObjects Z).prop ⟨op y.base⟩ y.fiber) :
    IsIso (stackFiniteLocallyFree_pullbackHom b y) := by
  apply finiteLocallyFree_isIso_of_ne_zero_fieldPoints _ _ (hA y) (hB y)
  intro K _ f h0
  let y' : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨Spec (CommRingCat.of K), (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y.fiber⟩
  let g : y' ⟶ y := ⟨f, 𝟙 _⟩
  have ht := stackFiniteLocallyFree_pullbackHom_trans b g
  have hz : (stackFiniteLocallyFree_trans A g).hom ≫ stackFiniteLocallyFree_pullbackHom b y' =
      (stackFiniteLocallyFree_trans A g).hom ≫ 0 :=
    ht.symm.trans ((congrArg (· ≫ (stackFiniteLocallyFree_trans B g).hom) h0).trans
      (Limits.zero_comp.trans Limits.comp_zero.symm))
  exact hy K f (h K y'.fiber ((cancel_epi (stackFiniteLocallyFree_trans A g).hom).1 hz))

/-- Let `b` be a map of rank-one modules on a stack and `T` a closed substack containing every
field-valued point at which `b` vanishes. Then the two modules are isomorphic on the open
complement of `T`. -/
theorem stackFiniteLocallyFree_iso_on_openComplement {S : Scheme.{u}} (X : StackOver S)
    (T : ClosedSubstack X.X) {A B : StackFiniteLocallyFreeModule X.X}
    (hA : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = 1)
    (hB : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = 1)
    (b : A.carrier ⟶ B.carrier)
    (h : ∀ (K : Type u) [Field K]
      (x : X.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      stackFiniteLocallyFree_pullbackHom b ⟨Spec (CommRingCat.of K), x⟩ = 0 →
        T.objects.prop ⟨op (Spec (CommRingCat.of K))⟩ x) :
    Nonempty ((stackFiniteLocallyFree_pullback (T.openComplement X).2.left A).carrier ≅
      (stackFiniteLocallyFree_pullback (T.openComplement X).2.left B).carrier) := by
  apply stackFiniteLocallyFree_carrierIso_of_isIso
    (stackFiniteLocallyFree_pullbackMap (T.openComplement X).2.left b)
  intro y
  exact (congrArg (fun z => IsIso z)
    (stackFiniteLocallyFree_pullbackHom_pullbackMap (T.openComplement X).2.left b y)).mpr
      (stackFiniteLocallyFree_isIso_of_openComplementObjects T hA hB b h _ y.fiber.property)

end HodgeAtoms.Stack
