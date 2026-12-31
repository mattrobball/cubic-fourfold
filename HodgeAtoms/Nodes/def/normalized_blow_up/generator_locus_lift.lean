module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.dominant
import Hironaka.Scheme.IdealSheaf.StalkIdeal
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.Topology.Sheaves.Stalks.Support
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- A dominant morphism of integral schemes induces an injective map on local rings at
every point: a section whose germ pulls back to zero pulls back to the zero section by
scheme-theoretic dominance, and a section with zero germ at the generic point is zero. -/
theorem stalkMap_injective_of_isDominant {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] [QuasiCompact f] (x : X) :
    Function.Injective (f.stalkMap x) := by
  haveI : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  refine IsAffineOpen.stalkMap_injective f hU x hxU (fun g hg => ?_)
  have hgg : X.presheaf.germ (f ⁻¹ᵁ U) x hxU (f.app U g) = 0 := by
    have e := Scheme.Hom.germ_appLE_apply f U (f ⁻¹ᵁ U) le_rfl hxU hxU g
    rw [hg] at e
    simpa [Scheme.Hom.appLE] using e
  obtain ⟨V, i, hxV, hVf⟩ := (TopCat.Presheaf.germ_eq_zero_iff _ _).mp hgg
  haveI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x, hxU⟩⟩
  haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hgenmem : genericPoint X ∈ f ⁻¹ᵁ U := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _
  have hgenV : genericPoint X ∈ V := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _
  have hfg0 : f.app U g = 0 := by
    apply germ_injective_of_isIntegral X (genericPoint X) hgenmem
    rw [map_zero]
    have hres := congrArg (fun F : Γ(X, f ⁻¹ᵁ U) ⟶ X.presheaf.stalk (genericPoint X) =>
        F.hom (f.app U g))
      (TopCat.Presheaf.germ_res X.presheaf i (genericPoint X) hgenV)
    simp only [CommRingCat.comp_apply] at hres
    rw [← hres, hVf]
    simp
  have hg0 : g = 0 := f.app_injective U (by rw [hfg0, map_zero])
  rw [hg0]
  simp

/-- The generator locus of `m` for a normalized blow-up `r : N ⟶ Q` pulls back along the
lift `l : X' ⟶ N` of `f ≫ p` to the generator locus of the pullback of `m` for `f`, where
`f` is the normalized blow-up of the pullback of the ideal along `p`. -/
theorem generatorLocus_lift_preimage {X Q X' N : Scheme.{u}} [IsIntegral X] [IsIntegral Q]
    [IsIntegral X'] [IsIntegral N] (p : X ⟶ Q) [IsAffineHom p] [QuasiCompact p]
    (hp : Function.Surjective p) (f : X' ⟶ X) [QuasiCompact f]
    {J : Q.IdealSheafData} (hf : IsNormalizedBlowUp (J.comap p) f)
    (r : N ⟶ Q) [QuasiCompact r] (hr : IsNormalizedBlowUp J r)
    (l : X' ⟶ N) (hlr : l ≫ r = f ≫ p) (T : Q.affineOpens) (m0 : Γ(Q, T.1))
    (hm0 : m0 ∈ J.ideal T) :
    l ⁻¹' generatorLocus J r T m0 =
      generatorLocus (J.comap p) f ⟨p ⁻¹ᵁ T.1, IsAffineOpen.preimage T.2 p⟩
        (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl m0) := by
  haveI := IsNormalizedBlowUp.isDominant hf
  haveI := IsNormalizedBlowUp.isDominant hr
  haveI : IsDominant p := ⟨hp.denseRange⟩
  have hgerm_app : ∀ {Y Z : Scheme.{u}} (φ : Y ⟶ Z) (U : Z.Opens) (x : Y)
      (hx : x ∈ φ ⁻¹ᵁ U) (s : Γ(Z, U)),
      Y.presheaf.germ (φ ⁻¹ᵁ U) x hx (φ.app U s) =
        (φ.stalkMap x).hom (Z.presheaf.germ U (φ x) hx s) := by
    intro Y Z φ U x hx s
    have e := Scheme.Hom.germ_appLE_apply φ U (φ ⁻¹ᵁ U) le_rfl hx hx s
    simpa [Scheme.Hom.appLE] using e
  ext x'
  have hpt : p (f x') = r (l x') := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hlr]
  constructor
  · intro hx'
    obtain ⟨hlx, hdiv⟩ := (mem_generatorLocus_iff J r T m0 (l x')).mp hx'
    have hx'0 : x' ∈ f ⁻¹ᵁ (p ⁻¹ᵁ T.1) := by
      change f x' ∈ p ⁻¹ᵁ T.1
      change p (f x') ∈ T.1
      rw [hpt]
      exact hlx
    have hgerm_eq : ∀ (s : Γ(Q, T.1)),
        X'.presheaf.germ (f ⁻¹ᵁ (p ⁻¹ᵁ T.1)) x' hx'0
            (f.app (p ⁻¹ᵁ T.1) (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl s)) =
          (l.stalkMap x').hom
            (N.presheaf.germ (r ⁻¹ᵁ T.1) (l x') hlx (r.app T.1 s)) := by
      intro s
      have h2 : p (f x') ∈ T.1 := hpt.symm ▸ hlx
      have e1 : (f ≫ p).app T.1 s =
          f.app (p ⁻¹ᵁ T.1) (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl s) := by
        rw [Scheme.Hom.comp_app]
        simp [Scheme.Hom.appLE, CategoryTheory.homOfLE_refl, RingHom.comp_apply]
        exact RingHom.comp_apply _ _ _
      calc X'.presheaf.germ (f ⁻¹ᵁ (p ⁻¹ᵁ T.1)) x' hx'0
            (f.app (p ⁻¹ᵁ T.1) (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl s))
          = X'.presheaf.germ ((f ≫ p) ⁻¹ᵁ T.1) x' hx'0 ((f ≫ p).app T.1 s) := by
            simp only [Scheme.Hom.comp_preimage]
            exact (congrArg _ e1).symm
        _ = ((f ≫ p).stalkMap x').hom (Q.presheaf.germ T.1 ((f ≫ p) x') h2 s) :=
            hgerm_app (f ≫ p) T.1 x' h2 s
        _ = ((l ≫ r).stalkMap x').hom (Q.presheaf.germ T.1 ((l ≫ r) x') hlx s) := by
            have e1 : ∀ (φ : X' ⟶ Q) (hφ : φ = f ≫ p) (h : φ x' ∈ T.1),
                ((f ≫ p).stalkMap x').hom (Q.presheaf.germ T.1 ((f ≫ p) x') h2 s) =
                  (φ.stalkMap x').hom (Q.presheaf.germ T.1 (φ x') h s) := by
              intro φ hφ h
              subst hφ
              rfl
            exact e1 (l ≫ r) hlr hlx
        _ = (l.stalkMap x').hom ((r.stalkMap (l x')).hom
              (Q.presheaf.germ T.1 (r (l x')) hlx s)) := by
            rw [Scheme.Hom.stalkMap_comp]
            rfl
        _ = (l.stalkMap x').hom
              (N.presheaf.germ (r ⁻¹ᵁ T.1) (l x') hlx (r.app T.1 s)) := by
            rw [hgerm_app r T.1 (l x') hlx s]
    refine (mem_generatorLocus_iff (J.comap p) f
      ⟨p ⁻¹ᵁ T.1, IsAffineOpen.preimage T.2 p⟩
      (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl m0) x').mpr ⟨hx'0, ?_⟩
    intro n hn
    rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_le J p T
      ⟨p ⁻¹ᵁ T.1, IsAffineOpen.preimage T.2 p⟩ le_rfl] at hn
    induction hn using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n0, hn0, rfl⟩ := hy
      rw [hgerm_eq m0, hgerm_eq n0]
      obtain ⟨u, hu⟩ := hdiv n0 hn0
      exact ⟨(l.stalkMap x').hom u, by rw [← map_mul, hu]⟩
    | zero => simp
    | add y z _ _ ihy ihz =>
      rw [map_add, map_add]
      exact dvd_add ihy ihz
    | smul a y _ ihy =>
      rw [smul_eq_mul, map_mul, map_mul]
      exact dvd_mul_of_dvd_right ihy _
  · intro hx'
    obtain ⟨hx'0, hdiv'⟩ := (mem_generatorLocus_iff (J.comap p) f
      ⟨p ⁻¹ᵁ T.1, IsAffineOpen.preimage T.2 p⟩
      (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl m0) x').mp hx'
    have hlx : l x' ∈ r ⁻¹ᵁ T.1 := by
      change r (l x') ∈ T.1
      rw [← hpt]
      exact hx'0
    have hgerm_eq : ∀ (s : Γ(Q, T.1)),
        X'.presheaf.germ (f ⁻¹ᵁ (p ⁻¹ᵁ T.1)) x' hx'0
            (f.app (p ⁻¹ᵁ T.1) (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl s)) =
          (l.stalkMap x').hom
            (N.presheaf.germ (r ⁻¹ᵁ T.1) (l x') hlx (r.app T.1 s)) := by
      intro s
      have h2 : p (f x') ∈ T.1 := hpt.symm ▸ hlx
      have e1 : (f ≫ p).app T.1 s =
          f.app (p ⁻¹ᵁ T.1) (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl s) := by
        rw [Scheme.Hom.comp_app]
        simp [Scheme.Hom.appLE, CategoryTheory.homOfLE_refl, RingHom.comp_apply]
        exact RingHom.comp_apply _ _ _
      calc X'.presheaf.germ (f ⁻¹ᵁ (p ⁻¹ᵁ T.1)) x' hx'0
            (f.app (p ⁻¹ᵁ T.1) (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl s))
          = X'.presheaf.germ ((f ≫ p) ⁻¹ᵁ T.1) x' hx'0 ((f ≫ p).app T.1 s) := by
            simp only [Scheme.Hom.comp_preimage]
            exact (congrArg _ e1).symm
        _ = ((f ≫ p).stalkMap x').hom (Q.presheaf.germ T.1 ((f ≫ p) x') h2 s) :=
            hgerm_app (f ≫ p) T.1 x' h2 s
        _ = ((l ≫ r).stalkMap x').hom (Q.presheaf.germ T.1 ((l ≫ r) x') hlx s) := by
            have e1 : ∀ (φ : X' ⟶ Q) (hφ : φ = f ≫ p) (h : φ x' ∈ T.1),
                ((f ≫ p).stalkMap x').hom (Q.presheaf.germ T.1 ((f ≫ p) x') h2 s) =
                  (φ.stalkMap x').hom (Q.presheaf.germ T.1 (φ x') h s) := by
              intro φ hφ h
              subst hφ
              rfl
            exact e1 (l ≫ r) hlr hlx
        _ = (l.stalkMap x').hom ((r.stalkMap (l x')).hom
              (Q.presheaf.germ T.1 (r (l x')) hlx s)) := by
            rw [Scheme.Hom.stalkMap_comp]
            rfl
        _ = (l.stalkMap x').hom
              (N.presheaf.germ (r ⁻¹ᵁ T.1) (l x') hlx (r.app T.1 s)) := by
            rw [hgerm_app r T.1 (l x') hlx s]
    refine (mem_generatorLocus_iff J r T m0 (l x')).mpr ⟨hlx, ?_⟩
    have hSspan : Ideal.span (↑(J.ideal T) : Set Γ(Q, T.1)) = J.ideal T :=
      le_antisymm (Ideal.span_le.mpr (fun x hx => hx)) Ideal.subset_span
    obtain ⟨n1, hn1mem, hn1gen⟩ := hr.exists_mem_generatorLocus T hSspan (l x') hlx
    obtain ⟨hx1, hn1div⟩ := (mem_generatorLocus_iff J r T n1 (l x')).mp hn1gen
    intro n0 hn0
    obtain ⟨u, hu⟩ := hn1div m0 hm0
    obtain ⟨v, hv⟩ := hn1div n0 hn0
    by_cases hzero : N.presheaf.germ (r ⁻¹ᵁ T.1) (l x') hlx (r.app T.1 n1) = 0
    · exact ⟨0, by rw [hv, hzero, zero_mul, mul_zero]⟩
    · have h2 : Q.presheaf.germ T.1 (r (l x')) hlx n1 ≠ 0 := by
        intro h0
        apply hzero
        rw [hgerm_app r T.1 (l x') hlx n1, h0]
        simp
      have hcast : ∀ (h : p (f x') ∈ T.1), cast (congrArg (fun y => ↥(Q.presheaf.stalk y)) hpt)
          (Q.presheaf.germ T.1 (p (f x')) h n1) =
          Q.presheaf.germ T.1 (r (l x')) hlx n1 := by
        intro h
        have key : ∀ (y : Q) (e : p (f x') = y) (hy : y ∈ T.1),
            cast (congrArg (fun y => ↥(Q.presheaf.stalk y)) e)
                (Q.presheaf.germ T.1 (p (f x')) h n1) =
              Q.presheaf.germ T.1 y hy n1 := by
          intro y e hy
          cases e
          rfl
        exact key (r (l x')) hpt hlx
      have h3 : X.presheaf.germ (p ⁻¹ᵁ T.1) (f x') hx'0
          (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl n1) ≠ 0 := by
        rw [Scheme.Hom.germ_appLE_apply p T.1 (p ⁻¹ᵁ T.1) le_rfl hx'0 (hpt.symm ▸ hlx) n1]
        intro h0
        apply h2
        have hinj := stalkMap_injective_of_isDominant p (f x')
        have hg0 : Q.presheaf.germ T.1 (p (f x')) (hpt.symm ▸ hlx) n1 = 0 :=
          hinj (by rw [h0, map_zero])
        rw [← hcast (hpt.symm ▸ hlx), hg0]
        have key : ∀ (y : Q) (e : p (f x') = y),
            cast (congrArg (fun y => ↥(Q.presheaf.stalk y)) e)
                (0 : ↥(Q.presheaf.stalk (p (f x')))) =
              (0 : ↥(Q.presheaf.stalk y)) := by
          intro y e
          cases e
          rfl
        exact key _ hpt
      have h4 : X'.presheaf.germ (f ⁻¹ᵁ (p ⁻¹ᵁ T.1)) x' hx'0
          (f.app (p ⁻¹ᵁ T.1) (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl n1)) ≠ 0 := by
        rw [hgerm_app f (p ⁻¹ᵁ T.1) x' hx'0 _]
        intro h0
        apply h3
        have hinj := stalkMap_injective_of_isDominant f x'
        have h5 : (f.stalkMap x').hom (X.presheaf.germ (p ⁻¹ᵁ T.1) (f x') hx'0
            (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl n1)) = (f.stalkMap x').hom 0 := by
          rw [h0, map_zero]
        exact hinj h5
      obtain ⟨w, hw⟩ := hdiv' (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl n1) (by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_le J p T
          ⟨p ⁻¹ᵁ T.1, IsAffineOpen.preimage T.2 p⟩ le_rfl]
        exact Ideal.mem_map_of_mem _ hn1mem)
      have hEq : X'.presheaf.germ (f ⁻¹ᵁ (p ⁻¹ᵁ T.1)) x' hx'0
            (f.app (p ⁻¹ᵁ T.1) (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl m0)) =
          X'.presheaf.germ (f ⁻¹ᵁ (p ⁻¹ᵁ T.1)) x' hx'0
            (f.app (p ⁻¹ᵁ T.1) (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl n1)) *
            (l.stalkMap x').hom u := by
        rw [hgerm_eq m0, hgerm_eq n1, hu, map_mul]
      have hLu : (l.stalkMap x').hom u * w = 1 := by
        have key : X'.presheaf.germ (f ⁻¹ᵁ (p ⁻¹ᵁ T.1)) x' hx'0
              (f.app (p ⁻¹ᵁ T.1) (p.appLE T.1 (p ⁻¹ᵁ T.1) le_rfl n1)) *
            (1 - (l.stalkMap x').hom u * w) = 0 := by
          rw [mul_sub, mul_one, ← mul_assoc, ← hEq, ← hw, sub_self]
        have h5 := (mul_eq_zero.mp key).resolve_left h4
        exact (sub_eq_zero.mp h5).symm
      have hunit : IsUnit u :=
        IsUnit.of_map (l.stalkMap x').hom u
          ⟨⟨(l.stalkMap x').hom u, w, hLu, by rw [mul_comm]; exact hLu⟩, rfl⟩
      obtain ⟨uinv, huinv⟩ := hunit
      refine ⟨((uinv⁻¹ : (N.presheaf.stalk (l x'))ˣ) : N.presheaf.stalk (l x')) * v, ?_⟩
      have h1 : (uinv : N.presheaf.stalk (l x')) *
          ((uinv⁻¹ : (N.presheaf.stalk (l x'))ˣ) : N.presheaf.stalk (l x')) = 1 := by
        exact_mod_cast uinv.mul_inv
      rw [hv, hu, ← huinv]
      calc N.presheaf.germ (r ⁻¹ᵁ T.1) (l x') hlx (r.app T.1 n1) * v
          = N.presheaf.germ (r ⁻¹ᵁ T.1) (l x') hlx (r.app T.1 n1) *
              (((uinv : N.presheaf.stalk (l x')) * ((uinv⁻¹ : (N.presheaf.stalk (l x'))ˣ) : N.presheaf.stalk (l x'))) * v) := by
            rw [h1]
            ring
        _ = (N.presheaf.germ (r ⁻¹ᵁ T.1) (l x') hlx (r.app T.1 n1) *
              (uinv : N.presheaf.stalk (l x'))) *
              (((uinv⁻¹ : (N.presheaf.stalk (l x'))ˣ) : N.presheaf.stalk (l x')) * v) := by ring

end HodgeAtoms
