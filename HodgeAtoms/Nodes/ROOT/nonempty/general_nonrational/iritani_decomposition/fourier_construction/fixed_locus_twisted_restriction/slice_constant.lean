module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stack_constant
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "S" => Spec (CommRingCat.of K)
/-- Test constancy of a predicate on slice objects on connected affine families. -/
theorem bigJFixed_slice_constant
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    [ConnectedSpace (StackPoints (StackOver.ofSlice F hG hS).X)]
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofSlice F hG hS))
    (P : F.obj ⟨op (Over.mk (𝟙 S))⟩ → Prop)
    (inv : ∀ {a b}, (a ≅ b) → (P a ↔ P b))
    (test : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))]
      (base : Spec (.of R) ⟶ S) [LocallyOfFiniteType base]
      (x : F.obj ⟨op (Over.mk base)⟩)
      (u v : Over.mk (𝟙 S) ⟶ Over.mk base),
      P ((F.map u.op.toLoc).toFunctor.obj x) → P ((F.map v.op.toLoc).toFunctor.obj x)) :
    ∀ a b, P a → P b := by
  let X := StackOver.ofSlice F hG hS
  let J := inclFibre (F := F) S (𝟙 S)
  let Q (x : X.X.toSchPseudofunctor.obj ⟨op S⟩) := ∃ w, P w ∧ Nonempty (J.obj w ≅ x)
  have qi {a b} (e : a ≅ b) : Q a ↔ Q b := by
    constructor
    · rintro ⟨w,h,⟨i⟩⟩
      exact ⟨w,h,⟨i ≪≫ e⟩⟩
    · rintro ⟨w,h,⟨i⟩⟩
      exact ⟨w,h,⟨i ≪≫ e.symm⟩⟩
  have q (w) : Q (J.obj w) ↔ P w := by
    refine ⟨?_,fun h => ⟨w,h,⟨Iso.refl _⟩⟩⟩
    rintro ⟨z,h,⟨e⟩⟩
    exact (inv (J.preimageIso e)).mp h
  intro a b ha
  apply (q b).mp
  refine (bigJFixed_stack_constant X hX Q qi ?_ (J.obj a) (J.obj b)
    (sliceExtension_g_mk _ a) (sliceExtension_g_mk _ b)).mp ((q a).mpr ha)
  intro R _ _ _ x ft u v hu hv
  let base := X.str x
  let z : F.obj ⟨op (Over.mk base)⟩ := (SliceExtension.base_eq x).symm ▸ x.1.fiber
  let i : SliceExtension.mk base z ≅ x := eqToIso (SliceExtension.mk_eta x)
  have cmp (t : Over.mk (𝟙 S) ⟶ Over.mk base) :
      Q ((X.X.toSchPseudofunctor.map t.left.op.toLoc).toFunctor.obj x) ↔
        P ((F.map t.op.toLoc).toFunctor.obj z) := by
    let e := isoP t z ≪≫ (SliceExtension.pull t.left).mapIso i
    exact (qi e).symm.trans (q _)
  let r : Over.mk (𝟙 S) ⟶ Over.mk base := Over.homMk u hu
  let s : Over.mk (𝟙 S) ⟶ Over.mk base := Over.homMk v hv
  exact fun h => (cmp s).mpr (test R base z r s ((cmp r).mp h))
end HodgeAtoms
