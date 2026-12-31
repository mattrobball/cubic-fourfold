module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_splitting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.local_lift_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

theorem chartLift_fibreSection {C : Type*} [Category* C] {X Y Z W : C}
    (m : X ⟶ Z) (n : Y ⟶ Z) [HasPullback m n] (a : X ⟶ W) (b : Y ⟶ W)
    (h : IsIso a ∧ ∃ s, s ≫ a = b ∧ s ≫ m = n) :
    IsIso a ∧ ∃ t, t ≫ pullback.fst m n ≫ a = b ∧ t ≫ pullback.snd m n = 𝟙 _ := by
  obtain ⟨ha, s, hs, hr⟩ := h
  have h : s ≫ m = 𝟙 _ ≫ n := hr.trans (Category.id_comp n).symm
  exact ⟨ha, pullback.lift s (𝟙 _) h, (pullback.lift_fst_assoc _ _ h _).trans hs,
    pullback.lift_snd _ _ h⟩

theorem localLiftSheaf_reduction
    {B : AlgSpace.{u}} {X₀ X₁ : Over B} {Y : Scheme.{u}}
    (p : AlgSpace.ofScheme.obj Y ⟶ B) (f : X₀ ⟶ Over.mk p) (j : X₀ ⟶ X₁)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.left.hom) :
    let D := exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj
    let P := algebraicSpaceLocalLiftSheaf p f j hj
    ∀ U (lift : P.obj.obj (op U)),
    let W := (D.choose.functor.obj U).object
    let c := D.choose_spec.choose_spec.choose_spec.choose.app U
    let l := algebraicSpaceStackMap lift.val.left
    let i := algebraicSpaceStackMap j.left
    let g := algebraicSpaceStackMap f.left
    U.object.v.vcomp i = (algebraicSpaceStackMap c).vcomp W.v ∧
    U.object.v.vcomp g = (algebraicSpaceStackMap c).vcomp l := by
  intro D P U lift W c l i g
  let v := D.choose_spec.choose
  obtain ⟨hv, hw, hc, -⟩ := D.choose_spec.choose_spec.choose_spec.choose_spec
  have hl : c ≫ lift.val.left = v.app U ≫ f.left := congrArg Over.Hom.left lift.property
  have e : U.object.v.vcomp i = (algebraicSpaceStackMap c).vcomp W.v := by
    apply strongTrans_eq_of_pt
    intro T x
    have eq : homOfStrongTrans U.object.v ≫ j.left.hom = c.hom ≫ homOfStrongTrans W.v := by
      rw [← hv U, ← hw (D.choose.functor.obj U)]
      exact congrArg (fun a => a.hom) (hc U).w.symm
    exact congrArg (fun a => a.app (op T) (Pseudofunctor.ofPresheaf.objEquiv (op T) x)) eq
  have d : U.object.v.vcomp g = (algebraicSpaceStackMap c).vcomp l := by
    apply strongTrans_eq_of_pt
    intro T x
    have eq : homOfStrongTrans U.object.v ≫ f.left.hom = c.hom ≫ lift.val.left.hom := by
      rw [← hv U]
      exact congrArg (fun a => a.hom) hl.symm
    exact congrArg (fun a => a.app (op T) (Pseudofunctor.ofPresheaf.objEquiv (op T) x)) eq
  exact ⟨e, d⟩

/-- A section of the geometric lift sheaf splits the ring fibre on the chart.
The first projection agrees, under chart comparison, with the given lift. -/
theorem localLiftSheaf_fibreSection
    {B : AlgSpace.{u}} {X₀ X₁ : Over B} {Y : Scheme.{u}}
    (p : AlgSpace.ofScheme.obj Y ⟶ B) (f : X₀ ⟶ Over.mk p) (j : X₀ ⟶ X₁)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.left.hom) :
    let D := exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj
    let P := algebraicSpaceLocalLiftSheaf p f j hj
    ∀ U (lift : P.obj.obj (op U)),
    let W := (D.choose.functor.obj U).object
    let c := D.choose_spec.choose_spec.choose_spec.choose.app U
    let l := algebraicSpaceStackMap lift.val.left
    let hX := algebraicSpace_isDeligneMumford X₀.left
    let hX' := algebraicSpace_isDeligneMumford X₁.left
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let i := algebraicSpaceStackMap j.left
    let g := algebraicSpaceStackMap f.left
    let hU := algebraicSpace_isDeligneMumford U.object.V
    let hW := algebraicSpace_isDeligneMumford W.V
    let V := inducedEtaleRingedToposMorphism U.object.v hX hU
    let V' := inducedEtaleRingedToposMorphism W.v hX' hW
    let J := inducedEtaleRingedToposMorphism i hX' hX
    let F := inducedEtaleRingedToposMorphism g hY hX
    let K := inducedEtaleRingedToposMorphism (algebraicSpaceStackMap c) hW hU
    let L := inducedEtaleRingedToposMorphism l hY hW
    ∃ (γ : @Iso ((ofAlgSpace U.object.V).toSchPseudofunctor ⟶ (ofAlgSpace X₁.left).toSchPseudofunctor) _
      (U.object.v.vcomp i) ((algebraicSpaceStackMap c).vcomp W.v))
      (δ : @Iso ((ofAlgSpace U.object.V).toSchPseudofunctor ⟶ (ofAlgSpace (AlgSpace.ofScheme.obj Y)).toSchPseudofunctor) _
      (U.object.v.vcomp g) ((algebraicSpaceStackMap c).vcomp l)),
    let σ := (ringedToposIsoSymm (etaleRingedToposCompositionIso i U.object.v hX' hX hU)).trans
      ((etaleRingedToposTwoCellIso hX' hU γ).trans
        (etaleRingedToposCompositionIso W.v (algebraicSpaceStackMap c) hX' hW hU))
    let τ := (ringedToposIsoSymm (etaleRingedToposCompositionIso g U.object.v hY hX hU)).trans
      ((etaleRingedToposTwoCellIso hY hU δ).trans
        (etaleRingedToposCompositionIso l (algebraicSpaceStackMap c) hY hW hU))
    let a := RingedToposMorphism.squareBaseRingMap J K V' V σ
    let b := RingedToposMorphism.squareBaseRingMap F K L V τ
    let H := ringedInverseImage V.geometric
    let m := H.map J.structureMap
    let n := H.map F.structureMap
    IsIso a.val ∧ ∃ t, t ≫ pullback.fst m n ≫ a.val = b.val ∧ t ≫ pullback.snd m n = 𝟙 _ := by
  intro D P U lift W c l hX hX' hY i g hU hW V V' J F K L
  obtain ⟨e, d⟩ := localLiftSheaf_reduction p f j hj U lift
  refine ⟨eqToIso e, eqToIso d, ?_⟩
  intro σ τ a b H m n
  exact chartLift_fibreSection m n a.val b.val
    (chartLift_ringSection hX hX' hY i g U.object W c l (eqToIso e) (eqToIso d))
end HodgeAtoms.Stack
