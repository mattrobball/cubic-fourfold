module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.unit_evaluation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.class_combinations
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.kernel_point_forms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points

/-!
# Combinations of pulled back classes whose relation is a square vanish locally
-/

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

local notation3 (prettyPrint := false) "aW " W:max =>
  CategoryTheory.Functor.obj (presheafToSheaf J (Type _))
    (CategoryTheory.Functor.obj yoneda W)
local notation3 (prettyPrint := false) "aM " k:max =>
  CategoryTheory.Functor.map (presheafToSheaf J (Type _))
    (CategoryTheory.Functor.map yoneda k)

set_option backward.isDefEq.respectTransparency false in
/-- Suppose the ring map is locally flat on pulled back sections. If a combination of pulled back
kernel sections equals a combination of pulled back squares, then the corresponding combination of
pulled back classes vanishes locally. -/
theorem exists_covering_sum_smul_moduleUnitEvaluation_class_eq_zero [HasBinaryProducts C]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {B A : Sheaf J CommRingCat.{w}} {B' A' : Sheaf K CommRingCat.{w}}
    (g : Sheaf.RingedToposMorphism B B') (φ : A ⟶ B) (φ' : A' ⟶ B')
    (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {I : SheafOfModules.{w} (ringCatSheaf A)}
    (j : I ⟶ SheafOfModules.unit (ringCatSheaf A))
    {M : SheafOfModules.{w} (ringCatSheaf B)}
    (cls : I ⟶ (SheafOfModules.restrictScalars.{w}
      ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ)).obj M)
    (hsq : ∀ V (x : I.val.obj (op V)),
      (show A.obj.obj (op V) from j.val.app (op V) x) ∈
          (RingHom.ker (φ.hom.app (op V)).hom) ^ 2 →
        (show M.val.obj (op V) from cls.val.app (op V) x) = 0)
    (P : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf B'))
    (adj : P ⊣ Sheaf.moduleDirectImage g)
    (flat : ∀ (W : D) (V : C) (p : (g.geometric.L.obj (aW V)).obj.obj (op W)) (n : ℕ)
        (r : Fin n → A.obj.obj (op V)) (c : Fin n → A'.obj.obj (op W)),
      ∑ k, c k * cotangentPulledBackRingSections g.geometric a p (r k) = 0 →
      ∃ R ∈ K W, ∀ ⦃W'⦄ (h : W' ⟶ W), R h →
        ∃ (V' : C) (f : V' ⟶ V) (p' : (g.geometric.L.obj (aW V')).obj.obj (op W')) (m : ℕ)
          (α : Fin n → Fin m → A.obj.obj (op V')) (β : Fin m → A'.obj.obj (op W')),
          (g.geometric.L.map (aM f)).hom.app (op W') p' =
              (g.geometric.L.obj (aW V)).obj.map h.op p ∧
          (∀ k, A'.obj.map h.op (c k) =
            ∑ l, β l * cotangentPulledBackRingSections g.geometric a p' (α k l)) ∧
          ∀ l, ∑ k, α k l * A.obj.map f.op (r k) = 0)
    (W : D) (V : C) (p : (g.geometric.L.obj (aW V)).obj.obj (op W)) (n : ℕ)
    (x : Fin n → I.val.obj (op V)) (c : Fin n → A'.obj.obj (op W)) (V₂ : C)
    (p₂ : (g.geometric.L.obj (aW V₂)).obj.obj (op W)) (m : ℕ)
    (s : Fin m → A.obj.obj (op V₂)) (e : Fin m → A'.obj.obj (op W))
    (hs : ∀ k, s k ∈ (RingHom.ker (φ.hom.app (op V₂)).hom) ^ 2)
    (heq : ∑ k, c k * cotangentPulledBackRingSections g.geometric a p
        (j.val.app (op V) (x k)) =
      ∑ k, e k * cotangentPulledBackRingSections g.geometric a p₂ (s k)) :
    ∃ R ∈ K W, ∀ ⦃W'⦄ (h : W' ⟶ W), R h →
      (P.obj M).val.map h.op (∑ k,
        (show (ringCatSheaf B').obj.obj (op W) from φ'.hom.app (op W) (c k)) •
          moduleUnitEvaluation g P adj p (cls.val.app (op V) (x k))) = 0 := by
  obtain ⟨p₃, hp₁, hp₂⟩ := inversePoint_exists_of_isLimit_binaryFan g.geometric
    (BinaryFan.mk (prod.fst : V ⨯ V₂ ⟶ V) prod.snd) (prodIsProd V V₂) p p₂
  let x₃ : Fin n → I.val.obj (op (V ⨯ V₂)) := fun k =>
    I.val.map (prod.fst : V ⨯ V₂ ⟶ V).op (x k)
  let s₃ : Fin m → A.obj.obj (op (V ⨯ V₂)) := fun k =>
    A.obj.map (prod.snd : V ⨯ V₂ ⟶ V₂).op (s k)
  let r₃ : Fin n → A.obj.obj (op (V ⨯ V₂)) := fun k => j.val.app (op (V ⨯ V₂)) (x₃ k)
  have hr₃ : ∀ k, cotangentPulledBackRingSections g.geometric a p₃ (r₃ k) =
      cotangentPulledBackRingSections g.geometric a p (j.val.app (op V) (x k)) := by
    intro k
    have nat : r₃ k = A.obj.map (prod.fst : V ⨯ V₂ ⟶ V).op (j.val.app (op V) (x k)) :=
      PresheafOfModules.naturality_apply j.val (prod.fst : V ⨯ V₂ ⟶ V).op (x k)
    refine (congrArg (cotangentPulledBackRingSections g.geometric a p₃) nat).trans ?_
    refine (pulledBackRingSections_map_point g.geometric a _ p₃ _).trans ?_
    exact congrArg (fun q => cotangentPulledBackRingSections g.geometric a q
      (j.val.app (op V) (x k))) hp₁
  have hs₃ : ∀ k, cotangentPulledBackRingSections g.geometric a p₃ (s₃ k) =
      cotangentPulledBackRingSections g.geometric a p₂ (s k) := by
    intro k
    refine (pulledBackRingSections_map_point g.geometric a _ p₃ _).trans ?_
    exact congrArg (fun q => cotangentPulledBackRingSections g.geometric a q (s k)) hp₂
  have rel : ∑ k, Fin.append c (fun i => -e i) k *
      cotangentPulledBackRingSections g.geometric a p₃ (Fin.append r₃ s₃ k) = 0 := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hr₃, hs₃, neg_mul, Finset.sum_neg_distrib]
    rw [heq, add_neg_cancel]
  obtain ⟨R, hR, h₁⟩ := flat W (V ⨯ V₂) p₃ (n + m) (Fin.append r₃ s₃)
    (Fin.append c (fun i => -e i)) rel
  refine ⟨R, hR, fun W' h hh => ?_⟩
  obtain ⟨V', f, p', t, α, β, hp', hc, hrel⟩ := h₁ h hh
  let y : Fin n → I.val.obj (op V') := fun k => I.val.map f.op (x₃ k)
  have hy : ∀ k, moduleUnitEvaluation g P adj
        ((g.geometric.L.obj (aW V)).obj.map h.op p) (cls.val.app (op V) (x k)) =
      moduleUnitEvaluation g P adj p' (cls.val.app (op V') (y k)) := by
    intro k
    refine Eq.trans ?_ (moduleUnitEvaluation_class_map g P adj φ cls f p' (x₃ k)).symm
    refine Eq.trans ?_ (moduleUnitEvaluation_class_map g P adj φ cls _ _ (x k)).symm
    refine congrArg (fun q => moduleUnitEvaluation g P adj q (cls.val.app (op V) (x k))) ?_
    have nat : (g.geometric.L.map (aM (prod.fst : V ⨯ V₂ ⟶ V))).hom.app (op W')
          ((g.geometric.L.obj (aW (V ⨯ V₂))).obj.map h.op p₃) =
        (g.geometric.L.obj (aW V)).obj.map h.op
          ((g.geometric.L.map (aM (prod.fst : V ⨯ V₂ ⟶ V))).hom.app (op W) p₃) :=
      NatTrans.naturality_apply (g.geometric.L.map (aM (prod.fst : V ⨯ V₂ ⟶ V))).hom h.op p₃
    refine Eq.symm ?_
    refine (congrArg ((g.geometric.L.map (aM (prod.fst : V ⨯ V₂ ⟶ V))).hom.app (op W'))
      hp').trans (nat.trans ?_)
    exact congrArg ((g.geometric.L.obj (aW V)).obj.map h.op) hp₁
  have hck : ∀ k, A'.obj.map h.op (c k) =
      ∑ l, β l * cotangentPulledBackRingSections g.geometric a p' (α (Fin.castAdd m k) l) := by
    intro k
    have h := hc (Fin.castAdd m k)
    rwa [Fin.append_left] at h
  have key : ∀ l, ∑ k,
      (show (ringCatSheaf B').obj.obj (op W') from φ'.hom.app (op W')
        (cotangentPulledBackRingSections g.geometric a p' (α (Fin.castAdd m k) l))) •
        moduleUnitEvaluation g P adj p' (cls.val.app (op V') (y k)) = 0 := by
    intro l
    let z : I.val.obj (op V') :=
      ∑ k, (show (ringCatSheaf A).obj.obj (op V') from α (Fin.castAdd m k) l) • y k
    have hz' : moduleUnitEvaluation g P adj p' (cls.val.app (op V') z) = ∑ k,
        (show (ringCatSheaf B').obj.obj (op W') from φ'.hom.app (op W')
          (cotangentPulledBackRingSections g.geometric a p' (α (Fin.castAdd m k) l))) •
          moduleUnitEvaluation g P adj p' (cls.val.app (op V') (y k)) := by
      refine (moduleUnitEvaluation_class_sum g P adj φ cls p' _).trans
        (Finset.sum_congr rfl fun k _ => ?_)
      exact moduleUnitEvaluation_class_smul g P adj φ φ' cls a comm p' _ _
    have hjz : (show A.obj.obj (op V') from j.val.app (op V') z) =
        ∑ k, α (Fin.castAdd m k) l * A.obj.map f.op (r₃ k) := by
      refine (map_sum (j.val.app (op V')).hom _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
      refine ((j.val.app (op V')).hom.map_smul _ _).trans ?_
      exact congrArg (fun q : A.obj.obj (op V') => α (Fin.castAdd m k) l * q)
        (PresheafOfModules.naturality_apply j.val f.op (x₃ k))
    have hsum := hrel l
    rw [Fin.sum_univ_add] at hsum
    simp only [Fin.append_left, Fin.append_right] at hsum
    have hmem : (show A.obj.obj (op V') from j.val.app (op V') z) ∈
        (RingHom.ker (φ.hom.app (op V')).hom) ^ 2 := by
      rw [hjz, eq_neg_of_add_eq_zero_left hsum]
      refine neg_mem (sum_mem fun k _ => Ideal.mul_mem_left _ _ ?_)
      exact map_mem_ker_sq φ _ _ (map_mem_ker_sq φ _ _ (hs k))
    refine hz'.symm.trans ?_
    refine (congrArg (fun m : M.val.obj (op V') => moduleUnitEvaluation g P adj p' m)
      (hsq V' z hmem)).trans ?_
    exact moduleUnitEvaluation_zero g P adj p'
  refine (map_sum_smul_moduleUnitEvaluation_class g P adj φ φ' cls h p x c).trans ?_
  have step : ∀ k,
      (show (ringCatSheaf B').obj.obj (op W') from φ'.hom.app (op W') (A'.obj.map h.op (c k))) •
        moduleUnitEvaluation g P adj ((g.geometric.L.obj (aW V)).obj.map h.op p)
          (cls.val.app (op V) (x k)) =
      ∑ l, (show (ringCatSheaf B').obj.obj (op W') from φ'.hom.app (op W') (β l)) •
        (show (ringCatSheaf B').obj.obj (op W') from φ'.hom.app (op W')
          (cotangentPulledBackRingSections g.geometric a p' (α (Fin.castAdd m k) l))) •
        moduleUnitEvaluation g P adj p' (cls.val.app (op V') (y k)) := by
    intro k
    have esum : (show (ringCatSheaf B').obj.obj (op W') from
          φ'.hom.app (op W') (A'.obj.map h.op (c k))) =
        ∑ l, (show (ringCatSheaf B').obj.obj (op W') from φ'.hom.app (op W') (β l)) *
          (show (ringCatSheaf B').obj.obj (op W') from φ'.hom.app (op W')
            (cotangentPulledBackRingSections g.geometric a p' (α (Fin.castAdd m k) l))) :=
      (congrArg (φ'.hom.app (op W')) (hck k)).trans
        ((map_sum (φ'.hom.app (op W')).hom _ _).trans
          (Finset.sum_congr rfl fun l _ => map_mul (φ'.hom.app (op W')).hom _ _))
    refine (congrArg₂ (fun (u : (ringCatSheaf B').obj.obj (op W'))
      (v : (P.obj M).val.obj (op W')) => u • v) esum (hy k)).trans ?_
    refine Finset.sum_smul.trans (Finset.sum_congr rfl fun l _ => mul_smul _ _ _)
  refine (Finset.sum_congr rfl fun k _ => step k).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  refine Finset.smul_sum.symm.trans ?_
  exact (congrArg (fun v : (P.obj M).val.obj (op W') =>
    (show (ringCatSheaf B').obj.obj (op W') from φ'.hom.app (op W') (β l)) • v) (key l)).trans
    (smul_zero _)

end HodgeAtoms
