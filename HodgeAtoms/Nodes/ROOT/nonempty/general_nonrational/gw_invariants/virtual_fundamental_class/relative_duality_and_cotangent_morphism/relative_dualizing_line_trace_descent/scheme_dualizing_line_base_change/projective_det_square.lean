module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_det_iso_base_change_roof
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_det_iso_of_iso
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NaiveCotangentPulledImmersionFormallySmooth

public section
open CategoryTheory
open scoped TensorProduct
universe u
namespace HodgeAtoms

/-- A commuting square with arbitrary quasi-isomorphism on the target side induces
a commuting square of determinants after scalar extension. -/
@[blueprint "projective_det_square"]
theorem projective_det_square
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K L T : CochainComplex (ModuleCat.{u} R) ℤ}
    {K' L' T' Z : CochainComplex (ModuleCat.{u} B) ℤ}
    {k k' l l' t₀ t₁ t₀' t₁' z₀ z₁ : ℕ} (hd : k = k')
    (hK : HasTwoTermProjectiveRanks K k (k - 1))
    (hL : HasTwoTermProjectiveRanks L l (l - 1))
    (hT : HasTwoTermProjectiveRanks T t₀ t₁)
    (b : T ⟶ K) (c : T ⟶ L) (f : K ⟶ L) [QuasiIso b] [QuasiIso c] [QuasiIso f]
    (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
    (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom)
    (H : Homotopy (b ≫ f) c)
    (hK' : HasTwoTermProjectiveRanks K' k' (k' - 1))
    (hL' : HasTwoTermProjectiveRanks L' l' (l' - 1))
    (hT' : HasTwoTermProjectiveRanks T' t₀' t₁')
    (b' : T' ⟶ K') (c' : T' ⟶ L') (f' : K' ⟶ L') [QuasiIso b'] [QuasiIso c'] [QuasiIso f']
    (hb₀' : Function.Surjective (b'.f 0).hom) (hb₁' : Function.Surjective (b'.f (-1)).hom)
    (hc₀' : Function.Surjective (c'.f 0).hom) (hc₁' : Function.Surjective (c'.f (-1)).hom)
    (H' : Homotopy (b' ≫ f') c')
    (W : (cochainComplexExtendScalars R B).obj K ≅ K')
    (v : (cochainComplexExtendScalars R B).obj L ⟶ L') [QuasiIso v]
    (hsq : (cochainComplexExtendScalars R B).map f ≫ v = W.hom ≫ f')
    (hZ : HasTwoTermProjectiveRanks Z z₀ z₁)
    (p : Z ⟶ (cochainComplexExtendScalars R B).obj L) (q : Z ⟶ L') [QuasiIso p] [QuasiIso q]
    (hp₀ : Function.Surjective (p.f 0).hom) (hp₁ : Function.Surjective (p.f (-1)).hom)
    (hq₀ : Function.Surjective (q.f 0).hom) (hq₁ : Function.Surjective (q.f (-1)).hom)
    (Hv : Homotopy (p ≫ v) q) :
    Nontrivial B →
    (affineTwoTermDetSpaceBaseChange hK (hasTwoTermProjectiveRanks_extendScalars hK)).symm ≪≫ₗ
      (affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁).baseChange R B ≪≫ₗ
      affineTwoTermDetSpaceBaseChange hL (hasTwoTermProjectiveRanks_extendScalars hL) =
    (TensorProduct.congr ((HomologicalComplex.Hom.isoApp W 0).toLinearEquiv.exteriorPower k)
        (((HomologicalComplex.Hom.isoApp W (-1)).toLinearEquiv.exteriorPower (k - 1)).symm.dualMap) ≪≫ₗ
      (eqToIso (congrArg (fun n => ModuleCat.of B
        ((⋀[B]^n (K'.X 0)) ⊗[B] Module.Dual B (⋀[B]^(n - 1) (K'.X (-1))))) hd)).toLinearEquiv) ≪≫ₗ
      affineTwoTermDetIso hK' hL' hT' b' c' hb₀' hb₁' hc₀' hc₁' ≪≫ₗ
      (affineTwoTermDetIso (hasTwoTermProjectiveRanks_extendScalars hL) hL' hZ p q
        hp₀ hp₁ hq₀ hq₁).symm := by
  intro hB
  subst k'
  have : Nontrivial R := (algebraMap R B).domain_nontrivial
  have bc {X Y : CochainComplex (ModuleCat.{u} R) ℤ} {a d e g : ℕ}
      (hx : HasTwoTermProjectiveRanks X a d) (hy : HasTwoTermProjectiveRanks Y e g)
      (m : X ⟶ Y) [QuasiIso m] : QuasiIso ((cochainComplexExtendScalars R B).map m) :=
    Stacks.NaiveCotangentPulledImmersion.quasiIso_extendScalars_map (algebraMap R B) m
      (fun j i h => ModuleCat.isZero_iff_subsingleton.mpr (hx.support j i h))
      (fun j i h => ModuleCat.isZero_iff_subsingleton.mpr (hy.support j i h)) (hP := hy.projective₀)
  have := bc hT hK b
  have := bc hT hL c
  have := bc hK hL f
  obtain ⟨D, -, roof, homotopic, -, comp⟩ := affineTwoTermDetIso_coherence B
  have hKB := hasTwoTermProjectiveRanks_extendScalars (B := B) hK
  have hLB := hasTwoTermProjectiveRanks_extendScalars (B := B) hL
  have hTB := hasTwoTermProjectiveRanks_extendScalars (B := B) hT
  let F := cochainComplexExtendScalars R B
  have hF : D hKB hLB (F.map f) inferInstance =
      (affineTwoTermDetSpaceBaseChange hK hKB).symm ≪≫ₗ
        (affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁).baseChange R B ≪≫ₗ
        affineTwoTermDetSpaceBaseChange hL hLB := by
    rw [roof hKB hLB hTB (F.map f) inferInstance (F.map b) (F.map c)
      (cochainComplex_extendScalars_map_surjective b 0 hb₀)
      (cochainComplex_extendScalars_map_surjective b (-1) hb₁)
      (cochainComplex_extendScalars_map_surjective c 0 hc₀)
      (cochainComplex_extendScalars_map_surjective c (-1) hc₁)
      (by rw [← Functor.map_comp]
          exact (ModuleCat.extendScalars (algebraMap R B)).mapHomotopy H)]
    dsimp only [F]
    rw [affineTwoTermDetIso_eq, affineTwoTermDetIso_eq, LinearEquiv.baseChange_trans,
      LinearEquiv.baseChange_symm,
      ← affineSurjectiveTwoTermDetIso_baseChange hT hK b hb₀ hb₁ hTB hKB,
      ← affineSurjectiveTwoTermDetIso_baseChange hT hL c hc₀ hc₁ hTB hLB]
    ext x
    simp
  have hs (i : ℤ) : Function.Surjective (W.hom.f i).hom := by
    intro y
    exact ⟨W.inv.f i y, (HomologicalComplex.Hom.isoApp W i).inv_hom_id_apply y⟩
  have hi (i : ℤ) : Function.Surjective (((𝟙 (F.obj K) : F.obj K ⟶ F.obj K).f i).hom) :=
    fun y => ⟨y, by simp⟩
  have hW : D hKB hK' W.hom inferInstance =
      TensorProduct.congr ((HomologicalComplex.Hom.isoApp W 0).toLinearEquiv.exteriorPower k)
        (((HomologicalComplex.Hom.isoApp W (-1)).toLinearEquiv.exteriorPower (k - 1)).symm.dualMap) := by
    rw [roof hKB hK' hKB W.hom inferInstance (𝟙 _) W.hom (hi 0) (hi (-1)) (hs 0) (hs (-1))
      (by rw [Category.id_comp]), affineTwoTermDetIso_eq,
      affineSurjectiveTwoTermDetIso_of_iso hKB hK' W]
    have hId := affineSurjectiveTwoTermDetIso_of_iso hKB hKB (Iso.refl _) (hi 0) (hi (-1))
    have hrefl (i : ℤ) : (HomologicalComplex.Hom.isoApp (Iso.refl (F.obj K)) i).toLinearEquiv =
        LinearEquiv.refl B ((F.obj K).X i) := by ext x; rfl
    rw [hrefl 0, hrefl (-1), LinearEquiv.exteriorPower_refl, LinearEquiv.exteriorPower_refl,
      LinearEquiv.refl_symm, LinearEquiv.dualMap_refl, TensorProduct.congr_refl_refl] at hId
    simp only [Iso.refl_hom] at hId
    rw [hId, LinearEquiv.refl_symm, LinearEquiv.refl_trans]
  have key := comp hKB hLB hL' (F.map f) v
  rw [homotopic hKB hL' (F.map f ≫ v) (W.hom ≫ f') inferInstance inferInstance
    (Homotopy.ofEq hsq), comp hKB hK' hL' W.hom f', hW, hF] at key
  rw [roof hK' hL' hT' f' inferInstance b' c' hb₀' hb₁' hc₀' hc₁' H',
    roof hLB hL' hZ v inferInstance p q hp₀ hp₁ hq₀ hq₁ Hv] at key
  apply LinearEquiv.ext
  intro x
  have hx := LinearEquiv.congr_fun key x
  simp only [LinearEquiv.trans_apply] at hx ⊢
  exact (LinearEquiv.eq_symm_apply _).mpr hx.symm

end HodgeAtoms
