module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The fibrewise predicate of avoiding a closed substack at all field-valued points. -/
def ClosedSubstack.openComplementObjects (X : StackInGroupoids.{u}) (Z : ClosedSubstack X) :
    X.toSchPseudofunctor.ObjectProperty where
  prop T x := ∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ T.as.unop),
    ¬ Z.objects.prop ⟨op (Spec (.of K))⟩ ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)

instance (X : StackInGroupoids.{u}) (Z : ClosedSubstack X) :
    (Z.openComplementObjects X).IsClosedUnderMapObj where
  map_obj {T S x} hx g := by
    intro K _ f hf
    let P : X.toSchPseudofunctor.ObjectProperty := Z.objects
    have : (P.prop ⟨op (Spec (.of K))⟩).IsClosedUnderIsomorphisms :=
      Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    apply hx K (f ≫ g.as.unop)
    exact (P.prop _).prop_of_iso
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp g f.op.toLoc)).symm.app x) hf

instance (X : StackInGroupoids.{u}) (Z : ClosedSubstack X) :
    (Z.openComplementObjects X).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T := ⟨by
    intro x y e hx K _ f hf
    let P : X.toSchPseudofunctor.ObjectProperty := Z.objects
    have : (P.prop ⟨op (Spec (.of K))⟩).IsClosedUnderIsomorphisms :=
      Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    exact hx K f ((P.prop _).prop_of_iso
      ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e.symm) hf)⟩

theorem ClosedSubstack.openComplement_isStack (X : StackInGroupoids.{u}) (Z : ClosedSubstack X) :
    (Z.openComplementObjects X).fullsubcategory.IsStack Scheme.fppfTopology := by
  apply (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff
    Scheme.fppfTopology (fun T => X.isGroupoid T.unop) _).2
  intro T x R hR hlocal K _ f hf
  have hle : Scheme.fppfTopology.{u} ≤ Scheme.jointlySurjectiveTopology := by
    rw [Scheme.jointlySurjectiveTopology_eq_toGrothendieck_jointlySurjectivePretopology]
    change Scheme.fppfPrecoverage.toGrothendieck ≤
      Scheme.jointlySurjectivePrecoverage.toPretopology.toGrothendieck
    rw [Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck]
    exact Precoverage.toGrothendieck_mono
      (show Scheme.fppfPrecoverage ≤ Scheme.jointlySurjectivePrecoverage from inf_le_left)
  have hcover := Scheme.mem_jointlySurjectiveTopology_iff_jointlySurjectivePretopology.mp
    (hle _ (Scheme.fppfTopology.pullback_stable f hR))
  change (R.pullback f).arrows ∈ Scheme.jointlySurjectivePrecoverage _ at hcover
  let kpoint : (Spec (.of K) : Scheme.{u}) := default
  obtain ⟨_, _, hg, y, _⟩ := hcover kpoint
  cases hg with
  | @of S g hg =>
    let h := S.fromSpecResidueField y
    have hgf : R (g ≫ f) := hg
    apply hlocal (g ≫ f) hgf _ h
    let P : X.toSchPseudofunctor.ObjectProperty := Z.objects
    have : P.IsClosedUnderMapObj := Z.isClosedUnderMapObj
    have hf' : P.prop ⟨op (Spec (.of K))⟩ ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) := hf
    have hmem := P.map_obj hf' (h ≫ g).op.toLoc
    let F := X.toSchPseudofunctor
    let e₁ := F.mapComp f.op.toLoc (h ≫ g).op.toLoc
    let e₂ := F.mapComp' (g ≫ f).op.toLoc h.op.toLoc (((h ≫ g) ≫ f).op.toLoc)
      (by rw [Category.assoc]; rfl)
    exact @CategoryTheory.ObjectProperty.prop_of_iso _ _ (P.prop _)
      (Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _) _ _
      ((Cat.Hom.toNatIso (e₁.symm ≪≫ e₂)).app x) hmem

/-- The complementary substack of a closed substack `Z` of `X`, together with its inclusion
over the base. In each fibre it consists of the objects whose pullbacks to all field spectra
avoid `Z`. Its structure map is the restriction of the structure map of `X`. -/
@[blueprint "closed_substack_open_complement"]
def ClosedSubstack.openComplement {B : Scheme.{u}} (X : StackOver B) (Z : ClosedSubstack X.X) :
    Σ U : StackOver B, StackOver.Hom U X :=
  let P := Z.openComplementObjects X.X
  let U₀ : StackInGroupoids.{u} :=
    ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid X.X P, Z.openComplement_isStack X.X⟩
  let U : StackOver B := ⟨U₀, Pseudofunctor.StrongTrans.vcomp P.ι X.toBase⟩
  ⟨U, CategoryTheory.Over.homMk P.ι rfl⟩

end HodgeAtoms.Stack
