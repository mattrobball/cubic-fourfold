module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem twoFibreProduct_dm_rep_pullback
    {M B C' : StackInGroupoids.{u}}
    {Mabs Babs Cabs : SchPseudofunctor.{u}}
    (hM : M.toSchPseudofunctor = Mabs)
    (hB : B.toSchPseudofunctor = Babs)
    (hC : C'.toSchPseudofunctor = Cabs)
    (p : Pseudofunctor.StrongTrans Mabs Babs)
    (q : Pseudofunctor.StrongTrans Cabs Babs)
    (hMDM : IsDeligneMumford M) (hBAlg : IsAlgebraicStack B) (hCAlg : IsAlgebraicStack C')
    (hq : IsRepresentableWith (fun _ _ _ => True) q) :
    let U := TauCeti.Stack.twoFiberProduct.{u + 1, u} p q
    let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let p' := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q
    let comm := twoFibreProductComm.{u, u + 1} p q
    ∃ (hUG : IsGroupoidValued U) (hUS : U.IsStack Scheme.fppfTopology),
      IsDeligneMumford ⟨U, hUG, hUS⟩ ∧
      IsRepresentableWith (fun _ _ _ => True) π ∧
      (∀ T : Scheme.{u},
        let t := (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)
        let square : CategoricalPullback.CatCommSqOver
            (p.app t).toFunctor (q.app t).toFunctor (U.obj t) :=
          { fst := (π.app t).toFunctor
            snd := (p'.app t).toFunctor
            iso := Cat.Hom.toNatIso
              { hom := comm.hom.as.app t
                inv := comm.inv.as.app t
                hom_inv_id := congrArg (fun m => m.as.app t) comm.hom_inv_id
                inv_hom_id := congrArg (fun m => m.as.app t) comm.inv_hom_id } }
        ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          _ _ _).obj square).IsEquivalence) := by
  subst hM hB hC
  let UStack : StackInGroupoids.{u} := twoFibreProductStack (X := M) (Y := B) (Z := C') p q
  have hUG : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} p q) := UStack.isGroupoid
  have hUS : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p q).IsStack Scheme.fppfTopology := UStack.isStack
  have hπ : IsRepresentableWith (fun _ _ _ => True) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) :=
    twoFibreProductFst_isRepresentableWith (X' := M) (S' := B) (F' := C') p q hq
  have hUDM : IsDeligneMumford ⟨TauCeti.Stack.twoFiberProduct.{u + 1, u} p q, hUG, hUS⟩ :=
    twoFibreProductStack_isDeligneMumford (M := M) (B := B) (C' := C') p q hMDM hBAlg hCAlg hq
  refine ⟨hUG, hUS, hUDM, hπ, ?_⟩
  intro T
  dsimp only
  let t := (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)
  let square : CategoricalPullback.CatCommSqOver
      (p.app t).toFunctor (q.app t).toFunctor ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p q).obj t) :=
    { fst := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q).app t).toFunctor
      snd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q).app t).toFunctor
      iso := Cat.Hom.toNatIso
        { hom := (twoFibreProductComm.{u, u + 1} p q).hom.as.app t
          inv := (twoFibreProductComm.{u, u + 1} p q).inv.as.app t
          hom_inv_id := congrArg (fun m => m.as.app t) (twoFibreProductComm.{u, u + 1} p q).hom_inv_id
          inv_hom_id := congrArg (fun m => m.as.app t) (twoFibreProductComm.{u, u + 1} p q).inv_hom_id } }
  let e : 𝟭 ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p q).obj t) ≅
      (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj square :=
    NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change (p.app t).toFunctor.map (𝟙 x.fst) ≫ x.iso.hom =
          x.iso.hom ≫ (q.app t).toFunctor.map (𝟙 x.snd)
        simp))
      (fun f => by
        apply CategoricalPullback.hom_ext
        · change f.fst ≫ 𝟙 _ = 𝟙 _ ≫ f.fst; simp
        · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd; simp)
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ e Functor.isEquivalence_refl

set_option backward.isDefEq.respectTransparency false in
private lemma markedCurveStackLiftToFamilies_full (n : ℕ) (S : Scheme.{0}) :
    ∀ t, ((markedCurveStackLiftToFamilies n S).app t).toFunctor.Full := by
  intro t
  dsimp only [markedCurveStackLiftToFamilies, markedCurveStackLiftToFamiliesApp,
    Functor.toCatHom_toFunctor]
  have : (ULiftHom.down (C := (markedCurveStack.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).IsEquivalence :=
    (ULiftHom.equiv (C := (markedCurveStack.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).isEquivalence_inverse
  have : (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).IsEquivalence :=
    (ShrinkHoms.equivalence ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).isEquivalence_inverse
  exact Functor.Full.comp _ _

set_option backward.isDefEq.respectTransparency false in
private lemma markedCurveStackLiftToFamilies_faithful (n : ℕ) (S : Scheme.{0}) :
    ∀ t, ((markedCurveStackLiftToFamilies n S).app t).toFunctor.Faithful := by
  intro t
  dsimp only [markedCurveStackLiftToFamilies, markedCurveStackLiftToFamiliesApp,
    Functor.toCatHom_toFunctor]
  have : (ULiftHom.down (C := (markedCurveStack.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).IsEquivalence :=
    (ULiftHom.equiv (C := (markedCurveStack.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).isEquivalence_inverse
  have : (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).IsEquivalence :=
    (ShrinkHoms.equivalence ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).isEquivalence_inverse
  exact Functor.Faithful.comp _ _

set_option backward.isDefEq.respectTransparency false in
/-- For any slice-level data of the stable-map comparison square with the stack-theoretic
properties of its sides (stable-map stack Deligne–Mumford, prestable-curve stack and universal
curve algebraic, the extended forgetful map representable, the extended universal projection
flat and representable), the 2-fibre product of the extended forgetful map and the extended
universal projection is a Deligne–Mumford stack, representable over the stable-map stack,
objectwise the categorical pullback, and the slice extension of the universal curve over the
stable-map stack is equivalent to it, compatibly with both projections and the commutation
cell. -/
@[blueprint "stable_map_square_cartesian"]
theorem stableMapSquare_cartesian
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let P := degreeStableMapProperty Y n β
    let M₀ := P.fullsubcategory
    let B₀ := prestableCurveStack n S
    let C := universalPrestableCurve.{0} n
    let C₀ := C.over S
    let q₀ := C.projectionOver S
    let pLarge := degreeForgetfulMorphism Y n β
    let qLarge := liftStrongTrans.{1} q₀ ≫ markedCurveStackLiftToFamilies n S
    let U₀ := tautologicalCurve Y n β
    let M := (stableMapDMRealization Y n β).X
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let Babs : SchPseudofunctor.{0} := sliceExtension B₀
    let Cabs : SchPseudofunctor.{0} := sliceExtension C₀
    ∀ (p₀ : M₀ ⟶ B₀)
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ pLarge)
      (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩))
      (hBS : B₀.IsStack (Scheme.fppfTopology.over S))
      (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C₀.obj ⟨T⟩))
      (hCS : C₀.IsStack (Scheme.fppfTopology.over S)),
      let B := (StackOver.ofSlice B₀ hBG hBS).X
      let C' := (StackOver.ofSlice C₀ hCG hCS).X
      ∀ (iM : M₀ ⟶ abs.comp Mabs)
        (iB : B₀ ⟶ abs.comp Babs)
        (iC : C₀ ⟶ abs.comp Cabs)
        (p : Mabs ⟶ Babs)
        (q : Cabs ⟶ Babs)
        (bCurve : Babs ⟶ markedCurveStack n)
        (_ib : iB ≫ abs.whiskerLeft bCurve ≅ 𝟙 B₀)
        (ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB)
        (iq : iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB),
        IsSliceInclusion.{1, 0, 0, 1} M₀ iM →
        IsSliceInclusion.{1, 0, 0, 1} B₀ iB →
        IsSliceInclusion.{1, 0, 0, 1} C₀ iC →
        IsDeligneMumford M → IsAlgebraicStack B → IsAlgebraicStack C' →
        IsRepresentableWith (fun _ _ _ => True) p →
        IsRepresentableWith (HoldsViaSome @Flat) q →
      let U := TauCeti.Stack.twoFiberProduct p q
      let π := TauCeti.Stack.twoFiberProduct.fst p q
      let p' := TauCeti.Stack.twoFiberProduct.snd p q
      let comm := twoFibreProductComm p q
      let π₀ : U₀.1 ⟶ M₀.comp catULift.{1} := U₀.2
      let p₀' : U₀.1 ⟶ C₀.comp catULift.{1} := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
      ∃ (hUG : IsGroupoidValued U) (hUS : U.IsStack Scheme.fppfTopology),
        IsDeligneMumford ⟨U, hUG, hUS⟩ ∧
        IsRepresentableWith (fun _ _ _ => True) π ∧
        (∀ T : Scheme.{0},
          let t := (⟨op T⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
          let square : CategoricalPullback.CatCommSqOver
              (p.app t).toFunctor (q.app t).toFunctor (U.obj t) :=
            { fst := (π.app t).toFunctor
              snd := (p'.app t).toFunctor
              iso := Cat.Hom.toNatIso
                { hom := comm.hom.as.app t
                  inv := comm.inv.as.app t
                  hom_inv_id := congrArg (fun m => m.as.app t) comm.hom_inv_id
                  inv_hom_id := congrArg (fun m => m.as.app t) comm.inv_hom_id } }
          ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
            _ _ _).obj square).IsEquivalence) ∧
        let U₀abs := sliceExtension U₀.1
        ∃ (iU : U₀.1 ⟶ abs.comp U₀abs)
          (eAbs : U₀abs ⟶ U.comp catULift.{1}),
          let leftπ := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)
          let rightπ := π₀ ≫ liftStrongTrans.{1} iM
          let leftp' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} p')
          let rightp' := p₀' ≫ liftStrongTrans.{1} iC
          ∃ (eπ : ∀ T, leftπ.app T ≅ rightπ.app T)
            (ep' : ∀ T, leftp'.app T ≅ rightp'.app T),
            (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
              U₀.1.map f ◁ (eπ b).hom ≫ (rightπ.naturality f).hom =
                (leftπ.naturality f).hom ≫
                  (eπ a).hom ▷ ((abs.comp Mabs).comp catULift.{1}).map f) ∧
            (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
              U₀.1.map f ◁ (ep' b).hom ≫ (rightp'.naturality f).hom =
                (leftp'.naturality f).hom ≫
                  (ep' a).hom ▷ ((abs.comp Cabs).comp catULift.{1}).map f) ∧
            IsSliceInclusion.{1, 0, 1, 1} U₀.1 iU ∧
            (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
            let cell :=
              ∀ (T : Over S) (x : U₀.1.obj ⟨op T⟩),
                let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
                let b := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
                let y : U.obj b := (eAbs.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
                ∃ m : (p₀.app t).toFunctor.obj x.fst ≅ (q₀.app t).toFunctor.obj x.snd,
                  ((markedCurveStackLiftToFamilies n S).app t).toFunctor.map (ULiftHom.up.map m.hom) =
                    (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
                  (comm.hom.as.app b).toNatTrans.app y ≫
                      (q.app b).toFunctor.map ((ep' t).hom.toNatTrans.app x).down ≫
                      (iq.hom.as.app t).toNatTrans.app x.snd =
                    (p.app b).toFunctor.map ((eπ t).hom.toNatTrans.app x).down ≫
                      (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom
            cell := by
  intro S P M₀ B₀ C C₀ q₀ pLarge qLarge U₀ M abs Mabs Babs Cabs
    p₀ mp hBG hBS hCG hCS B C' iM iB iC p q bCurve _ib ip iq hiM hiB hiC hMDM hBAlg hCAlg hp hq
  have hqTrue : IsRepresentableWith (fun _ _ _ => True) q :=
    ⟨hq.1, hq.2.1, fun T t => let ⟨R, _⟩ := hq.2.2 T t; ⟨R, trivial⟩⟩
  obtain ⟨hUG, hUS, hUDM, hπ, hPull⟩ :=
    twoFibreProduct_dm_rep_pullback (M := M) (B := B) (C' := C')
      (degreeForgetfulMorphism_realization Y n β) rfl rfl p q hMDM hBAlg hCAlg hqTrue
  refine ⟨hUG, hUS, hUDM, hπ, hPull, ?_⟩
  obtain ⟨iU, eAbs, eπ, ep', hnatπ, hnatp', hiU, heAbs, hcell⟩ :=
    twoFibreProduct_sliceExtension_comparison (S := S) (M₀ := M₀) (B₀ := B₀) (C₀ := C₀)
      p₀ q₀
      (markedCurveStackLiftToFamilies n S)
      (markedCurveStackLiftToFamilies_full n S)
      (markedCurveStackLiftToFamilies_faithful n S)
      pLarge mp U₀.1 U₀.2 (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge)
      (by rfl) HEq.rfl HEq.rfl
      Mabs Babs Cabs rfl rfl rfl
      iM iB iC p q ip iq hiM hiB hiC
  refine ⟨iU, eAbs, eπ, ep', ?_, ?_, ?_, ?_, ?_⟩
  · intro a b f
    have h1 := hnatπ f
    dsimp only [abs, S] at h1 ⊢
    exact h1
  · intro a b f
    have h1 := hnatp' f
    dsimp only [abs, S] at h1 ⊢
    exact h1
  · exact hiU
  · exact heAbs
  · intro cell T x
    obtain ⟨m, hm1, hm2⟩ := hcell T x x HEq.rfl rfl rfl
    exact ⟨m, hm1, by simpa only [eqToHom_refl, Category.comp_id] using hm2⟩

end HodgeAtoms.Stack
