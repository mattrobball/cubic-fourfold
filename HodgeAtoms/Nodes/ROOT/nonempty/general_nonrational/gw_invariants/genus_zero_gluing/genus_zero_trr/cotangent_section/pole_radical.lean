module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family.api
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniStalks
import StacksFrontier.AlgebraicGeometry.Spaces.FlatFieldCover
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_product_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.pole_fibre_linear
open CategoryTheory.Pseudofunctor (CoGrothendieck)

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
open IsLocalRing
local notation "res[" X ", " h "]" => CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))
local notation "pb[" f ", " V ", " T ", " e "]" => CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

private theorem isRadical_span_of_stalk {B : Scheme.{0}} (b : B ⟶ S₀) [Smooth b]
    (U : B.affineOpens) (a : Γ(B,U))
    (H : ∀ (x : B) (hx : x ∈ U.val),
      (B.presheaf.germ _ x hx).hom a ∉ maximalIdeal (B.presheaf.stalk x) ^ 2) :
    (Ideal.span {a}).IsRadical := by
  intro t ht
  obtain ⟨n,hn⟩ := ht
  apply Ideal.mem_of_localization_maximal
  intro P hP
  let y : PrimeSpectrum Γ(B,U) := ⟨P,hP.isPrime⟩
  let x := U.property.fromSpec y
  have hx : x ∈ U.val := by
    change x ∈ (U.val : Set B)
    rw [← U.property.range_fromSpec]
    exact ⟨y,rfl⟩
  let R := B.presheaf.stalk x
  let : Algebra Γ(B,U) R := TopCat.Presheaf.algebra_section_stalk B.presheaf (⟨x,hx⟩ : U.val)
  have : IsLocalization.AtPrime R P := U.property.isLocalization_stalk' y hx
  have : IsRegularLocalRing R := Stacks.Chow.isRegularLocalRing_stalk_of_smooth b x
  let f := algebraMap Γ(B,U) R
  have ht' : f t ∈ Ideal.span {f a} := by
    by_cases hm : f a ∈ maximalIdeal R
    · have prime := TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hm (H x hx)
      exact prime.mem_of_pow_mem n (by rw [← map_pow]; exact Ideal.mem_span_singleton.mpr (map_dvd f (Ideal.mem_span_singleton.mp hn)))
    · rw [Ideal.span_singleton_eq_top.mpr (show IsUnit (f a) from not_not.mp hm)]
      trivial
  let e := IsLocalization.algEquiv P.primeCompl R (Localization.AtPrime P)
  rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
  simpa only [f, AlgEquiv.commutes] using map_dvd e (Ideal.mem_span_singleton.mp ht')

private theorem crossPole_pullback_point {B : Scheme.{0}} (p : B) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (r : Spec (.of K) ⟶ B), ∀ z, r z = p := by
  let K := AlgebraicClosure (B.residueField p)
  let a : B.residueField p ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap (B.residueField p) (AlgebraicClosure (B.residueField p)))
  exact ⟨K, inferInstance, inferInstance, Spec.map a ≫ B.fromSpecResidueField p,
    fun z => B.fromSpecResidueField_apply p (Spec.map a z)⟩

private theorem crossPole_germ_notMem {X B Y : Scheme.{0}} (p : X ⟶ B) {K : Type} [Field K]
    (φ : Y ⟶ X) (q : Y ⟶ Spec (.of K)) (r : Spec (.of K) ⟶ B) (h : φ ≫ p = q ≫ r)
    (z : Y) (c : X ⟶ S₀) [Smooth c] (x y : X.presheaf.stalk (φ z))
    (hx : (φ.stalkMap z).hom x ∉ maximalIdeal (Y.presheaf.stalk z) ^ 2)
    (hy : (φ.stalkMap z).hom y ∉ maximalIdeal (Y.presheaf.stalk z) ^ 2)
    (t : B.presheaf.stalk (p (φ z))) (he : x*y = (p.stalkMap (φ z)).hom t) :
    t ∉ maximalIdeal (B.presheaf.stalk (p (φ z))) ^ 2 := by
  have : IsRegularLocalRing (X.presheaf.stalk (φ z)) :=
    Stacks.Chow.isRegularLocalRing_stalk_of_smooth c _
  let I := (maximalIdeal (Y.presheaf.stalk z) ^ 2).comap (φ.stalkMap z).hom
  have hi : maximalIdeal (X.presheaf.stalk (φ z)) ^ 2 ≤ I := by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow]
    exact pow_le_pow_left' (map_maximalIdeal_le _) _
  have hz : ∀ u ∈ maximalIdeal (B.presheaf.stalk ((φ ≫ p) z)), ((φ ≫ p).stalkMap z).hom u = 0 := by
    rw [h]
    intro u hu
    rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp, RingHom.comp_apply]
    have hfield := Stacks.AlgebraicGeometry.isField_stalk_Spec_field K (q z)
    have hzero : (r.stalkMap (q z)).hom u = 0 := by
      by_contra hn
      obtain ⟨a, ha⟩ := hfield.mul_inv_cancel hn
      exact (show (r.stalkMap (q z)).hom u ∈ maximalIdeal _ from
        (map_maximalIdeal_le _ (Ideal.mem_map_of_mem _ hu))) (IsUnit.of_mul_eq_one _ ha)
    exact (congrArg (q.stalkMap z).hom hzero).trans (map_zero _)
  have hI : (maximalIdeal (B.presheaf.stalk (p (φ z)))).map (p.stalkMap (φ z)).hom ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro u hu
    have eq := hz u hu
    rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp, RingHom.comp_apply] at eq
    exact (show (φ.stalkMap z).hom ((p.stalkMap (φ z)).hom u) ∈ maximalIdeal (Y.presheaf.stalk z) ^ 2 from
      eq.symm ▸ Ideal.zero_mem _)
  intro ht
  apply crossPole_product_notMem I hi (x := x) (y := y) hx hy
  rw [he]
  have ht' := Ideal.mem_map_of_mem (p.stalkMap (φ z)).hom ht
  rw [Ideal.map_pow] at ht'
  exact (pow_le_pow_left' hI 2) ht'

/-- In a pointed genus zero prestable family with smooth base and smooth total space and at most one node in each geometric fibre, the value of the normalized pole at the third mark generates a radical ideal on every affine open where the pole is defined. -/
theorem crossPole_isRadical
    {s : ℕ} {B : Scheme.{0}} (P : PointedPrestableFamily B (s + 3))
    (gen : GenusZero P.toBase) (b : B ⟶ S₀) [Smooth b]
    (c : P.total ⟶ S₀) [Smooth c]
    (one : ∀ (K : Type) [Field K] [IsAlgClosed K] (r : Spec (.of K) ⟶ B),
      ∃ (F : PointedPrestableFamily (Spec (.of K)) (s + 3)) (φ : F.total ⟶ P.total),
        IsPullback φ F.toBase P.toBase r ∧ (∀ i, F.marking i ≫ φ = r ≫ P.marking i) ∧
        ∀ x y : F.total, x ∉ F.toBase.smoothLocus → y ∉ F.toBase.smoothLocus → x = y)
    (U : B.affineOpens) (G : NormalPole P 0 1 U) (h20 : (2 : Fin (s + 3)) ≠ 0) :
    (Ideal.span {G.at h20}).IsRadical := by
  apply isRadical_span_of_stalk b
  intro z hz hsq
  have h10 : (1 : Fin (s+3)) ≠ 0 := one_ne_zero
  have h21 : (2 : Fin (s+3)) ≠ 1 := by
    intro h
    have hh : 2 % (s+3) = 1 % (s+3) := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hh
    contradiction
  obtain ⟨V,hv,⟨H⟩⟩ := exists_normalPole P gen h10.symm z
  let W := U.val ⊓ V
  obtain ⟨F,_,_,_,hF⟩ := G.exists_restrict (B₀ := W) inf_le_left
  obtain ⟨D,_,_,_,_⟩ := H.exists_restrict (B₀ := W) inf_le_right
  have hw : z ∈ W := ⟨hz,hv⟩
  have hf : (B.presheaf.germ W z hw).hom (F.at h20) ∈ maximalIdeal (B.presheaf.stalk z) ^ 2 := by
    rw [hF h20]
    exact (B.presheaf.germ_res_apply (homOfLE (show W ≤ U.val from inf_le_left)) z hw _).symm ▸ hsq
  obtain ⟨L,_,_,r,hr⟩ := crossPole_pullback_point z
  obtain ⟨Q,φ,sq,hm,hQ⟩ := one L r
  have hW : ⊤ ≤ r ⁻¹ᵁ W := fun t _ => show r t ∈ W by rw [hr]; exact hw
  obtain ⟨F',_,_,eF,aF⟩ := NormalPole.exists_baseChange (P' := Q) (P := P) sq hm F hW
  obtain ⟨D',_,_,eD,_⟩ := NormalPole.exists_baseChange (P' := Q) (P := P) sq hm D hW
  have hf' : F'.at h20 = 0 := by
    rw [aF h20]
    by_contra ne
    let u := pb[r,W,⊤,hW] (F.at h20)
    let E := Scheme.ΓSpecIso (.of L)
    have hu : E.hom.hom u ≠ 0 := fun h =>
      ne ((ConcreteCategory.bijective_of_isIso E.hom).1 (h.trans (map_zero _).symm))
    have unit : IsUnit u := by
      have h := (isUnit_iff_ne_zero.mpr (show (E.hom.hom u : L) ≠ 0 from hu)).map E.inv.hom
      exact (show E.inv.hom (E.hom.hom u) = u from ConcreteCategory.congr_hom E.hom_inv_id u) ▸ h
    unfold u at unit
    have hz' : z ∈ B.basicOpen (F.at h20) := by
      have h := Scheme.basicOpen_of_isUnit (X := Spec (.of L)) unit
      rw [Scheme.basicOpen_appLE] at h
      let t := IsLocalRing.closedPoint L
      have ht : t ∈ (⊤ : (Spec (.of L)).Opens) ⊓ r ⁻¹ᵁ B.basicOpen (F.at h20) := h.symm ▸ trivial
      exact hr t ▸ (show r t ∈ B.basicOpen (F.at h20) from ht.2)
    exact (show (B.presheaf.germ W z hw).hom (F.at h20) ∈ maximalIdeal _ from
      Ideal.pow_le_self (by decide : 2 ≠ 0) hf) ((B.mem_basicOpen _ z hw).mp hz')
  obtain ⟨x,hx,hy,hx',hy'⟩ := crossPole_fibre_linear Q (GenusZero.of_isPullback sq gen)
    hQ F' D' h20 hf'
  have hbase : P.toBase (φ x) = z := by rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, hr]
  have off {i : Fin (s+3)} (h : x ∈ offMark Q i) : φ x ∈ offMark P i := by
    have sqm : IsPullback (Q.marking i) r φ (P.marking i) := by
      refine .of_right ?_ (hm i) sq.flip
      rw [Q.marking_comp_toBase, P.marking_comp_toBase]
      exact IsPullback.id_horiz r
    rw [mem_offMark, Scheme.Pullback.range_fst_of_isPullback sqm] at h
    rw [mem_offMark]
    exact h
  obtain ⟨C,hc,cb,a,eq⟩ := NormalPole.product_constant gen F D h10.symm
    ((F.at_eq h10).trans (F.value _)) ((D.at_eq h10.symm).trans (D.value _)) hw
  let N := (P.toBase ⁻¹ᵁ C ⊓ offMark P 0) ⊓ offMark P 1
  have e : N ≤ P.toBase ⁻¹ᵁ C := inf_le_left.trans inf_le_left
  have l : N ≤ P.toBase ⁻¹ᵁ W ⊓ offMark P 0 := fun _ hn => ⟨cb hn.1.1, hn.1.2⟩
  have j : N ≤ P.toBase ⁻¹ᵁ W ⊓ offMark P 1 := fun _ hn => ⟨cb hn.1.1, hn.2⟩
  have m : C ≤ P.marking 2 ⁻¹ᵁ N := fun _ ht =>
    ⟨le_preimage_offMark P h20 C ht, (le_preimage_offMark P h21 C ht).2⟩
  have eq' := eq e l j
  have eval := congrArg (pb[P.marking 2, N, C, m]) eq'
  rw [map_mul, appLE_functionRestrict, marking_appLE_toBase P 2 e m le_rfl, res_self] at eval
  have ha : (B.presheaf.germ C z hc).hom a ∈ maximalIdeal (B.presheaf.stalk z) ^ 2 := by
    rw [← eval, map_mul]
    apply Ideal.mul_mem_right
    have hres := B.presheaf.germ_res_apply (homOfLE cb) z hc (F.at h20)
    rw [F.at_eq, functionRestrict_appLE] at hres
    rw [F.at_eq] at hf
    exact (congrArg (fun w => w ∈ maximalIdeal (B.presheaf.stalk z) ^ 2) hres).mpr hf
  have hxN : φ x ∈ N := ⟨⟨show P.toBase (φ x) ∈ C by rwa [hbase],off hx.2⟩,off hy.2⟩
  have key := congrArg (P.total.presheaf.germ N (φ x) hxN).hom eq'
  rw [map_mul] at key
  have app := congrArg (fun k => CommRingCat.Hom.hom k a) (P.toBase.appLE_germ C N e hxN)
  have point {i j : Fin (s+3)} (F : NormalPole P i j W) (F' : NormalPole Q i j ⊤)
      (eF : ∀ {T : Q.total.Opens} (h₁ : T ≤ Q.toBase ⁻¹ᵁ ⊤ ⊓ offMark Q i)
        (h₂ : T ≤ φ ⁻¹ᵁ (P.toBase ⁻¹ᵁ W ⊓ offMark P i)),
        res[Q.total,h₁] F'.h = pb[φ,_,T,h₂] F.h)
      (d : N ≤ P.toBase ⁻¹ᵁ W ⊓ offMark P i) (h : x ∈ Q.toBase ⁻¹ᵁ ⊤ ⊓ offMark Q i) :
      (φ.stalkMap x).hom ((P.total.presheaf.germ N (φ x) hxN).hom (res[P.total,d] F.h)) =
      (Q.total.presheaf.germ _ x h).hom F'.h := by
    let T := (Q.toBase ⁻¹ᵁ ⊤ ⊓ offMark Q i) ⊓ φ ⁻¹ᵁ (P.toBase ⁻¹ᵁ W ⊓ offMark P i)
    have ht : x ∈ T := ⟨h,d hxN⟩
    have eqn := congrArg (Q.total.presheaf.germ T x ht).hom (eF inf_le_left inf_le_right)
    have hp := congrArg (fun k => CommRingCat.Hom.hom k F.h)
      (φ.appLE_germ _ T (show T ≤ φ ⁻¹ᵁ (P.toBase ⁻¹ᵁ W ⊓ offMark P i) from inf_le_right) ht)
    exact (congrArg (φ.stalkMap x).hom (P.total.presheaf.germ_res_apply (homOfLE d) _ hxN F.h)).trans
      (hp.symm.trans (eqn.symm.trans (Q.total.presheaf.germ_res_apply (homOfLE inf_le_left) x ht F'.h)))
  have h₁ := point F F' eF l hx
  have h₂ := point D D' eD j hy
  rw [← h₁] at hx'
  rw [← h₂] at hy'
  have hxC : P.toBase (φ x) ∈ C := e hxN
  apply crossPole_germ_notMem P.toBase φ Q.toBase r sq.w x c _ _ hx' hy'
    ((B.presheaf.germ C _ hxC).hom a) (key.trans app)
  exact (show ∀ (y : B) (h : y = z) (h' : y ∈ C),
    (B.presheaf.germ _ y h').hom a ∈ maximalIdeal (B.presheaf.stalk y) ^ 2 from
      fun y h => by subst y; exact fun _ => ha) _ hbase hxC

end HodgeAtoms
