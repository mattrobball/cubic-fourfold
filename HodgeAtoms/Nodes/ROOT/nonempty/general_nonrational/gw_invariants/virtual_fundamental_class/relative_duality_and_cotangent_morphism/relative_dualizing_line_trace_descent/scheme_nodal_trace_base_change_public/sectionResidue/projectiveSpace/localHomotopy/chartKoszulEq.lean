module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.localHomotopy.chartBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.singleToPushforwardRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitNatural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.Extend.GraphKernel
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.AffineReflexivePowerTilde
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pushforward pullbackComp pushforwardComp
  pullbackCongr pushforwardCongr pullbackObjUnitIso pullbackPushforwardAdjunction
  derivedPushforwardBaseChange)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n
local notation "O[" X "]" => 𝟙_ (Scheme.Modules X)

private theorem comp_assoc_paste {C : Type*} [Category* C] {x y z w v : C}
    (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) (k : w ⟶ v) (p : x ⟶ w) (q : y ⟶ v) (r : x ⟶ v)
    (h1 : f ≫ g ≫ h = p) (h2 : (g ≫ h) ≫ k = q) (h3 : p ≫ k = r) :
    f ≫ q = r := by
  rw [← h3, ← h1, ← h2]
  simp only [Category.assoc]

private theorem openChart_hst_κ_abstract {X Y X' Y' : Scheme.{u}}
    {i : Y ⟶ X} {j : X' ⟶ X} {k : Y' ⟶ Y} {i' : Y' ⟶ X'} (w : k ≫ i = i' ≫ j)
    {N : Y.Modules} {T : X.Modules} {M' T' : X'.Modules} {N' : Y'.Modules}
    (e' : M' ⟶ (pushforward i').obj N')
    (ε : (pullback i).obj ((pushforward i).obj N) ≅ N)
    (ε' : (pullback i').obj M' ≅ N')
    (hε : ε.hom = (pullbackPushforwardAdjunction i).counit.app N)
    (hε' : ε'.hom = (pullback i').map e' ≫ (pullbackPushforwardAdjunction i').counit.app N')
    (ψ : M' ≅ (pullback j).obj ((pushforward i).obj N))
    (d : (pullback k).obj N ≅ N')
    (t : (pullback j).obj T ≅ T')
    (hsq : (pullbackCongr w.symm).app ((pushforward i).obj N) ≪≫
        ((pullbackComp k i).app ((pushforward i).obj N)).symm ≪≫ (pullback k).mapIso ε ≪≫ d =
      ((pullbackComp i' j).app ((pushforward i).obj N)).symm ≪≫ (pullback i').mapIso ψ.symm ≪≫ ε')
    {c : ℕ}
    (ρ : R[i].obj ((D[Y, 0]).obj N) ⟶ (D[X, -(c : ℤ)]).obj T)
    (κ' : R[i'].obj ((D[Y', 0]).obj N') ⟶ (D[X', -(c : ℤ)]).obj T')
    (m : (D[X', 0]).obj M' ⟶ (D[X', -(c : ℤ)]).obj T')
    (hκ_bc : directImageBaseChange i i' j k ⟨w⟩ 0 d ≫ κ' =
      L[j].map ρ ≫ isSchemeAffinePullSingle j (-(c : ℤ)) t)
    (hκ_unit : ((D[X', 0]).map e' ≫ DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward i')
          (ComplexShape.up ℤ) 0).app N').inv) ≫ β[i'].app ((K[Y', 0]).obj N')) ≫ κ' = m) :
    L[j].map (DerivedCategory.Q.map
          (((HomologicalComplex.singleMapHomologicalComplex (pushforward i)
            (ComplexShape.up ℤ) 0).app N).inv) ≫
          β[i].app ((K[Y, 0]).obj N) ≫ ρ) ≫
        isSchemeAffinePullSingle j (-(c : ℤ)) t =
      isSchemeAffinePullSingle j 0 ψ.symm ≫ m := by
  have hst := singleToPushforward_restrict w 0 (𝟙 ((pushforward i).obj N)) e' ε ε'
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact hε) hε' ψ.symm d hsq
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hst
  have hκ_bc' : (derivedPushforwardBaseChange i i' j k ⟨w⟩).app ((D[Y, 0]).obj N) ≫
      R[i'].map (isSchemeAffinePullSingle k 0 d) ≫ κ' =
      L[j].map ρ ≫ isSchemeAffinePullSingle j (-(c : ℤ)) t := by
    rw [← Category.assoc, ← directImageBaseChange_eq i i' j k ⟨w⟩ 0 d]
    exact hκ_bc
  have h3 : (isSchemeAffinePullSingle j 0 ψ.symm ≫
      (D[X', 0]).map e' ≫ DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward i')
          (ComplexShape.up ℤ) 0).app N').inv) ≫ β[i'].app ((K[Y', 0]).obj N')) ≫ κ' =
      isSchemeAffinePullSingle j 0 ψ.symm ≫ m := by
    rw [Category.assoc, hκ_unit]
  rw [L[j].map_comp, L[j].map_comp]
  simp only [Category.assoc]
  rw [← L[j].map_comp_assoc]
  exact comp_assoc_paste _ _ _ _ _ _ _ hst (by simpa [Category.assoc] using hκ_bc') h3

/-- On an affine Koszul chart with `IsIso k`, the chain map from the tilde Koszul complex induced by
`φ` agrees in `DerivedCategory (Spec A).Modules` with the chain map induced by `e` and the Koszul
top evaluation cochain map `q_mod`. -/
theorem openChart_koszul_Q_eq {S P : Scheme.{u}} (σ : S ⟶ P) (T : P.Modules) {c : ℕ}
    (ρ : R[σ].obj ((D[S, 0]).obj O[S]) ⟶ (D[P, -(c : ℤ)]).obj T)
    {A : CommRingCat.{u}} (r : Fin c → A)
    (a : Spec A ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ S)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) σ a)
    [IsIso k]
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (hρ : IsKoszulTraceDegreeZero σ O[S] T (by omega) ρ r a k sq (structureSheafFrame k) t)
    (I : CochainComplex P.Modules ℤ)
    (e : (K[P, -(c : ℤ)]).obj T ⟶ I)
    (φ : (K[P, 0]).obj ((pushforward σ).obj O[S]) ⟶ I)
    (hφ : DerivedCategory.Q.map φ = DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward σ)
          (ComplexShape.up ℤ) 0).app O[S]).inv) ≫
        β[σ].app ((K[S, 0]).obj O[S]) ≫ ρ ≫ DerivedCategory.Q.map e) :
    let F := tilde.functor A
    haveI : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
    let I_id := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I_id
    let q_hom := CommRingCat.ofHom (Ideal.Quotient.mk I_id)
    let L' := ModuleCat.of B (ULift.{u} B)
    let B' := (ModuleCat.restrictScalars q_hom.hom).obj L'
    let A' := ModuleCat.of A A
    let K_X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (koszulCochain r)
    let I_X := ((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
    ∃ q_mod : koszulCochain r ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).obj A',
      koszulTopValue r q_mod = (-1 : A) ^ (c * (c - 1) / 2) ∧
      let φ_K : K_X ⟶ I_X :=
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (koszulCochainAug r) ≫
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app B').hom ≫
          (K[Spec A, 0]).map (openChartQuotientIso σ r a k sq.w).hom ≫
          ((HomologicalComplex.singleMapHomologicalComplex (pullback a) (ComplexShape.up ℤ) 0).app
            ((pushforward σ).obj O[S])).inv ≫
          ((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map φ
      let e_K : K_X ⟶ I_X :=
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map q_mod ≫
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) (-(c : ℤ))).app A').hom ≫
          (K[Spec A, -(c : ℤ)]).map t.inv ≫
          ((HomologicalComplex.singleMapHomologicalComplex (pullback a) (ComplexShape.up ℤ) (-(c : ℤ))).app T).inv ≫
          ((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map e
      DerivedCategory.Q.map φ_K = DerivedCategory.Q.map e_K := by
  cases A with | of A_ring =>
  let A : CommRingCat.{u} := CommRingCat.of A_ring
  intro F I_id B q_hom L' B' A' K_X I_X
  have : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  have : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
  have : F.IsLeftAdjoint := (tilde.adjunction (R := A)).isLeftAdjoint
  have : Limits.PreservesFiniteColimits F := inferInstance
  obtain ⟨σ₀, q_mod, κ', hq_top, hq_eq, hκ_bc, hκ_unit⟩ :=
    isKoszulTraceDegreeZero_unshifted σ O[S] T (by omega) ρ r a k sq (structureSheafFrame k) t hρ
  refine ⟨q_mod, hq_top, ?_⟩
  intro φ_K e_K
  let i' := Spec.map q_hom
  let ψ := openChartQuotientIso σ r a k sq.w
  have : IsClosedImmersion i' :=
    IsClosedImmersion.spec_of_surjective q_hom Ideal.Quotient.mk_surjective
  have hε_iso : IsIso ((pullbackPushforwardAdjunction σ).counit.app O[S]) :=
    isIso_counit_app_of_factor_closed_open σ k i' a sq.w O[S]
  have hε'_iso : IsIso ((pullback i').map (tildeRestrictScalarsIsoPushforward q_hom L').hom ≫
      (pullbackPushforwardAdjunction i').counit.app (tilde L')) :=
    restrictScalarsTranspose_isIso q_hom L'
  let ε : (pullback σ).obj ((pushforward σ).obj O[S]) ≅ O[S] := @asIso _ _ _ _ _ hε_iso
  let ε' : (pullback i').obj (F.obj B') ≅ tilde L' := @asIso _ _ _ _ _ hε'_iso
  have hκ_bc' : directImageBaseChange σ i' a k ⟨sq.w⟩ 0 (structureSheafFrame k) ≫ κ' =
      L[a].map ρ ≫ isSchemeAffinePullSingle a (-(c : ℤ)) t := by
    simpa [i', q_hom, I_id] using hκ_bc
  have hκ_unit' : ((D[Spec A, 0]).map (tildeRestrictScalarsIsoPushforward q_hom L').hom ≫
      DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pushforward i')
        (ComplexShape.up ℤ) 0).app (tilde L')).inv) ≫
      β[i'].app ((K[Spec (CommRingCat.of B), 0]).obj (tilde L'))) ≫ κ' =
      tildeDerivedMap σ₀ := by
    have h_aff :
        (D[Spec A, 0]).map (tildeRestrictScalarsIsoPushforward q_hom L').hom ≫
          DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pushforward i')
            (ComplexShape.up ℤ) 0).app (tilde L')).inv) ≫
          β[i'].app ((K[Spec (CommRingCat.of B), 0]).obj (tilde L')) =
        affineDirectImageUnit (Ideal.Quotient.mk I_id) 0 L' := by
      rw [affineDirectImageUnit_eq (Ideal.Quotient.mk I_id) 0 L']
      rfl
    rw [h_aff]
    exact hκ_unit
  have hst_κ := openChart_hst_κ_abstract sq.w (tildeRestrictScalarsIsoPushforward q_hom L').hom
    ε ε' rfl rfl ψ (structureSheafFrame k) t
    (openChart_hsq_iso σ r a k sq.w ε rfl ε' rfl) ρ κ' (tildeDerivedMap σ₀) hκ_bc' hκ_unit'
  have hQ_φK := Q_map_tilde_pullback_chain (M := B') a 0 (koszulCochainAug r) ψ.hom φ
  have hQ_eK := Q_map_tilde_pullback_chain (M := A') a (-(c : ℤ)) q_mod t.inv e
  have hmid := openChart_hmid σ T ρ a ψ t σ₀ I e φ hφ hst_κ
  refine hQ_φK.trans (Eq.trans ?_ hQ_eK.symm)
  rw [hmid, tildeDerivedMap_eq σ₀]
  dsimp only [F, B', L', q_hom, B, I_id, A', CommRingCat.hom_ofHom]
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_app_assoc,
    ← (tilde.functor (CommRingCat.of A_ring)).mapDerivedCategory.map_comp_assoc, hq_eq]

end HodgeAtoms
