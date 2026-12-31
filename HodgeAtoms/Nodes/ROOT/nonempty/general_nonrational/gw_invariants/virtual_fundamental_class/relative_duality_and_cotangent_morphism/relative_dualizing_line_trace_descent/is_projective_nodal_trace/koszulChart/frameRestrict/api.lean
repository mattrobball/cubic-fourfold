module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.dual

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedAdjunction derivedPullbackComp
  derivedStructureSheaf pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- The diagram chase for the restriction of the frame of the nodal line. -/
theorem frameLine_restrict_chase {𝒳 𝒳' : Type*} [Category 𝒳] [Category 𝒳'] (G : 𝒳 ⥤ 𝒳')
    {L K V R U : 𝒳} {S : 𝒳} (x : L ≅ K) (l : K ≅ V) (s : V ≅ R) (ρ : R ≅ U) (w : U ≅ S)
    {M : 𝒳} (w' : S ≅ M) (Θ : U ≅ M) (hΘ : Θ = w ≪≫ w')
    {L' K' V' R' U' S' M' : 𝒳'} (cL : G.obj L ≅ L') (cK : G.obj K ≅ K') (x' : L' ≅ K') (l' : K' ≅ V')
    (s' : V' ≅ R') (ρ' : R' ≅ U') (w₁ : U' ≅ S') (w₂ : S' ≅ M') (Θ' : U' ≅ M') (hΘ' : Θ' = w₁ ≪≫ w₂)
    (v : G.obj V ≅ V') (uG : G.obj U ≅ U')
    (h1 : x' = cL.symm ≪≫ G.mapIso x ≪≫ cK) (h2 : cK ≪≫ l' = G.mapIso l ≪≫ v)
    (h3 : v ≪≫ s' ≪≫ ρ' = G.mapIso (s ≪≫ ρ) ≪≫ uG) :
    x' ≪≫ l' ≪≫ s' ≪≫ ρ' ≪≫ w₁ ≪≫ w₂ =
      (cL.symm ≪≫ G.mapIso ((x ≪≫ l ≪≫ s ≪≫ ρ ≪≫ w ≪≫ w') ≪≫ Θ.symm) ≪≫ uG) ≪≫ Θ' := by
  subst hΘ hΘ' h1
  have e2 := congrArg Iso.hom h2
  have e3 := congrArg Iso.hom h3
  ext1
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc, Iso.symm_hom,
    Iso.trans_inv] at e2 e3 ⊢
  rw [reassoc_of% e2, reassoc_of% e3]
  simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The frame of the nodal dualizing line on a chart that `IsNodalKoszulChart` uses restricts to
smaller affine opens. -/
theorem nodalKoszulFrame_restrict_aux
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))] (r : Fin c → A)
    (hI : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
    (a : Spec (CommRingCat.of A) ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶ C) [Flat k]
    [Flat (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k)]
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (sq' : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))))))) i (Spec.map (CommRingCat.ofHom φ) ≫ a))
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent) :
    nodalKoszulFrame c b f i hi hr hs rank (CommRingCat.of A') (φ ∘ r) (Spec.map (CommRingCat.ofHom φ) ≫ a)
        (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k) sq' (pullbackFrameRestrict _ k eE) (targetFrameRestrict _ a t) hD =
      lineFrameRestrict _ k
        (nodalKoszulFrame c b f i hi hr hs rank (CommRingCat.of A) r a k sq eE t hD) := by
  have hsym := targetFrameRestrict_trans_tildeSelf (Spec.map (CommRingCat.ofHom φ)) a t
  have hqa : Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))))) ≫
        Spec.map (CommRingCat.ofHom φ) := by
    rw [← Spec.map_comp, ← Spec.map_comp]; rfl
  unfold nodalKoszulFrame
  rw [lineFrameRestrict_eq_frame, pullbackFrameRestrict_eq]
  refine frameLine_restrict_chase _ _ _ _ _ _ _ _ (unitIsoTildeULift_eq _) _ _ _ _ _ _ _ _ _
    (unitIsoTildeULift_eq _) (pullbackTargetComparison _) _ (pullback_mapIso_comp _ _ _) ?_
    (pullbackTargetComparison_tail _)
  rw [hsym]
  have hch := pullbackFrameRestrict_chain k i _ a _ _ _ hqa sq sq' (t ≪≫ tildeSelf)
    ((@asIso _ _ _ _ ((pullbackExteriorPowerComparison i (c + 1)).app _) inferInstance).symm ≪≫
      (pullback i).mapIso (ExistsUnique.exists (projectiveSpaceDifferentialTwist (c + 1) b)).choose)
  dsimp only at hch ⊢
  rw [hch]
  exact affineLocalDeterminantIdentification_pullback (projToSpec R M) i (c + 1) hs
    (Nat.succ_pos c) hr rank k _ _ eE

end HodgeAtoms
