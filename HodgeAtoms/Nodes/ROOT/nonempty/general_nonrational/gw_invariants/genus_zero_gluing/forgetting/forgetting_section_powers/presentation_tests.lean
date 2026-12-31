module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.fibre_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.fibre_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.old_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.transfer_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.presentation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
public section
open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open CategoryTheory.Bicategory
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The fibrewise description of the contraction away from the old marking
gives both tests on the absolute presentations, over the marked section. -/
theorem forgettingSection_presentation_tests
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    {hN : IsDeligneMumford (stableMapDMRealization Y (n+1) β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (q : StableMapMarkedCotangentPresentation Y (n+1) β hN) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let M := (degreeStableMapProperty Y n β).fullsubcategory
    let N := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let A := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    let C := (tautologicalCurve Y n β).1
    let D := (tautologicalCurve Y (n+1) β).1
    ∀ (s : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
        (stableMapDMRealization Y (n+1) β).X.toSchPseudofunctor)
      (σ : M ⟶ N) (ρ : D ⟶ C) (R : q.U.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor),
      IsCoherentSliceComparison (degreeForgetfulMorphism_realization Y n β)
        (degreeForgetfulMorphism_realization Y (n+1) β) σ s →
      Nonempty ((q.iU ≫ A.whiskerLeft q.eU) ≫ A.whiskerLeft (liftStrongTrans.{1} R) ≅
        ρ ≫ (p.iU ≫ A.whiskerLeft p.eU)) →
      (∀ T : Over (Spec (.of ℂ)),
        let E := fun x : D.obj ⟨op T⟩ =>
          (σ.app ⟨op T⟩).toFunctor.essImage (ULiftHom.objDown.{1,1} x.fst)
        let U := fun y : C.obj ⟨op T⟩ => ∀ t : T.left,
          (yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)) t ∉
            Set.range (y.fst.obj.of.obj.curve.marking i)
        let r := (ρ.app ⟨op T⟩).toFunctor
        (∀ y, U y → ∃ x, E x ∧ Nonempty (r.obj x ⟶ y)) ∧
          ∀ x y, E x → E y → U (r.obj x) → U (r.obj y) →
            Function.Bijective (fun f : x ⟶ y => r.map f)) →
      ∃ O : ∀ T : Scheme.{0}, p.U.toSchPseudofunctor.obj ⟨op T⟩ → T.Opens,
        (∀ T x y, (x ≅ y) → O T x = O T y) ∧
        (∀ (T V : Scheme.{0}) (g : V ⟶ T) x,
          O V ((p.U.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = g ⁻¹ᵁ O T x) ∧
        (∀ j : Fin n, j ≠ i → ∀ T x, O T (((p.σ j).app ⟨op T⟩).toFunctor.obj x) = ⊤) ∧
        ∀ T : Scheme.{0},
          let E := fun x => (s.app ⟨op T⟩).toFunctor.essImage ((q.π.app ⟨op T⟩).toFunctor.obj x)
          let H := (R.app ⟨op T⟩).toFunctor
          (∀ y, O T y = ⊤ → ∃ x, E x ∧ Nonempty (H.obj x ≅ y)) ∧
          ∀ x y, E x → E y → O T (H.obj x) = ⊤ → O T (H.obj y) = ⊤ →
            Function.Bijective (fun f : x ⟶ y => H.map f) := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro M N A C D s σ ρ R hs hR tests
  obtain ⟨O,inv,nat,value,mem⟩ := markedCotangent_opens p i
  obtain ⟨π,hπ,proj⟩ := markedCotangent_projIso q
  refine ⟨O,inv,nat,mem,?_⟩
  intro T E H
  let J := fun g : T ⟶ Spec (.of ℂ) => inclFibre (F := D) T g ⋙ (q.eU.app ⟨op T⟩).toFunctor ⋙
      (ULiftHom.down : ULiftHom.{1} (q.U.toSchPseudofunctor.obj ⟨op T⟩) ⥤ _)
  let K := fun g : T ⟶ Spec (.of ℂ) => inclFibre (F := C) T g ⋙ (p.eU.app ⟨op T⟩).toFunctor ⋙
      (ULiftHom.down : ULiftHom.{1} (p.U.toSchPseudofunctor.obj ⟨op T⟩) ⥤ _)
  obtain ⟨hj,cj,-⟩ := slicePresentation_fibre_cover (P := q.U.toSchPseudofunctor)
    q.isSliceInclusion_iU q.eU T (q.eU_isEquivalence T)
  obtain ⟨hk,ck,sep⟩ := slicePresentation_fibre_cover (P := p.U.toSchPseudofunctor)
    p.isSliceInclusion_iU p.eU T (p.eU_isEquivalence T)
  have := p.U.isGroupoid T
  refine slicePresentation_transfer_open
    (C := fun g : T ⟶ Spec (.of ℂ) => D.obj ⟨op (Over.mk g)⟩)
    (D := fun g : T ⟶ Spec (.of ℂ) => C.obj ⟨op (Over.mk g)⟩)
    J K (fun g => (hj g).some) (fun g => (hk g).some) cj ck sep
    (fun f => IsGroupoid.all_isIso f) (fun g => (ρ.app ⟨op (Over.mk g)⟩).toFunctor) H
    (fun g => (slicePresentation_fibre_square q.isSliceInclusion_iU p.isSliceInclusion_iU
      q.eU p.eU ρ R T g hR.some).some) E (fun y => O T y = ⊤)
    (fun g x => (σ.app ⟨op (Over.mk g)⟩).toFunctor.essImage (ULiftHom.objDown.{1,1} x.fst))
    (fun _ y => ∀ t : T, (yoneda.preimage (y.snd.val.section_.hom ≫
      y.iso.inv.hom.iso.hom.1.left.hom)) t ∉ Set.range (y.fst.obj.of.obj.curve.marking i))
    ?_ ?_ (fun g => (tests (Over.mk g)).1) (fun g => (tests (Over.mk g)).2)
  · intro g x a u
    exact slicePresentation_essImage (degreeForgetfulMorphism_realization Y n β)
      (degreeForgetfulMorphism_realization Y (n+1) β) σ s q.π π hπ hs T g
      (ULiftHom.objDown.{1,1} x.fst) (J g |>.obj x) a u (proj (Over.mk g) x).some
  · intro g y b v
    exact value T g y b ((ULiftHom.up : p.U.toSchPseudofunctor.obj ⟨op T⟩ ⥤
      ULiftHom.{1} (p.U.toSchPseudofunctor.obj ⟨op T⟩)).mapIso v)

end HodgeAtoms.Stack
