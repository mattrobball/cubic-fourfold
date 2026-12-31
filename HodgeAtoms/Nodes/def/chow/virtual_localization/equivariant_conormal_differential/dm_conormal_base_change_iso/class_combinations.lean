module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.unit_evaluation
import Mathlib.CategoryTheory.Sites.LocallySurjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points

/-!
# Combinations of pulled back classes in a module pull-back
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

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  {B A : Sheaf J CommRingCat.{w}} {B' A' : Sheaf K CommRingCat.{w}}
  (g : Sheaf.RingedToposMorphism B B')
  {M : SheafOfModules.{w} (ringCatSheaf B)}
  (P : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf B'))
  (adj : P ⊣ Sheaf.moduleDirectImage g)
  (φ : A ⟶ B) (φ' : A' ⟶ B')
  {I : SheafOfModules.{w} (ringCatSheaf A)}
  (cls : I ⟶ (SheafOfModules.restrictScalars.{w}
    ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ)).obj M)

/-- The pulled back class of a restricted section is the pulled back class at the image of the
point. -/
theorem moduleUnitEvaluation_class_map {V V' : C} {U : D} (f : V' ⟶ V)
    (p : (g.geometric.L.obj (aW V')).obj.obj (op U)) (x : I.val.obj (op V)) :
    (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (I.val.map f.op x))) = (moduleUnitEvaluation g P adj ((g.geometric.L.map (aM f)).hom.app (op U) p)
      (cls.val.app (op _) (x))) := by
  have h1 : cls.val.app (op V') (I.val.map f.op x) =
      ((SheafOfModules.restrictScalars.{w}
        ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ)).obj M).val.map f.op
        (cls.val.app (op V) x) :=
    PresheafOfModules.naturality_apply cls.val f.op x
  exact (congrArg (fun m : M.val.obj (op V') => moduleUnitEvaluation g P adj p m) h1).trans
    (moduleUnitEvaluation_pull g P adj f p (cls.val.app (op V) x))

/-- The pulled back class is semilinear over the map of the new ring sheaves. -/
theorem moduleUnitEvaluation_class_smul
    (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {V : C} {U : D} (p : (g.geometric.L.obj (aW V)).obj.obj (op U))
    (r : A.obj.obj (op V)) (x : I.val.obj (op V)) :
    (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) ((show (ringCatSheaf A).obj.obj (op V) from r) • x))) =
      (show (ringCatSheaf B').obj.obj (op _) from φ'.hom.app (op _) (cotangentPulledBackRingSections g.geometric a p r)) • (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (x))) := by
  have h1 : (show M.val.obj (op V) from
      cls.val.app (op V) ((show (ringCatSheaf A).obj.obj (op V) from r) • x)) =
      (show (ringCatSheaf B).obj.obj (op V) from φ.hom.app (op V) r) •
        (show M.val.obj (op V) from cls.val.app (op V) x) :=
    (cls.val.app (op V)).hom.map_smul _ _
  have sqr : φ'.hom.app (op U) (cotangentPulledBackRingSections g.geometric a p r) =
      cotangentPulledBackRingSections g.geometric g.structureMap p (φ.hom.app (op V) r) :=
    RingHom.congr_fun
      (cotangentPulledBackRingSections_square g.geometric φ φ' a g.structureMap comm p) r
  refine (congrArg (fun m : M.val.obj (op V) => moduleUnitEvaluation g P adj p m) h1).trans
    ((moduleUnitEvaluation_smul g P adj p _ _).trans ?_)
  exact congrArg (fun s : B'.obj.obj (op U) =>
    (show (ringCatSheaf B').obj.obj (op U) from s) • (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (x)))) sqr.symm

/-- The pulled back class commutes with finite sums. -/
theorem moduleUnitEvaluation_class_sum {V : C} {U : D}
    (p : (g.geometric.L.obj (aW V)).obj.obj (op U)) {n : ℕ} (x : Fin n → I.val.obj (op V)) :
    (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (∑ k, x k))) = ∑ k, (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (x k))) := by
  have add : ∀ y z : I.val.obj (op V), (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (y + z))) = (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (y))) + (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (z))) := by
    intro y z
    have h1 : cls.val.app (op V) (y + z) = cls.val.app (op V) y + cls.val.app (op V) z :=
      (cls.val.app (op V)).hom.map_add y z
    exact (congrArg (fun m : M.val.obj (op V) => moduleUnitEvaluation g P adj p m) h1).trans
      (moduleUnitEvaluation_add g P adj p _ _)
  exact map_sum (AddMonoidHom.mk' (fun y : I.val.obj (op V) => (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (y)))) add) x Finset.univ

/-- Restricting a combination of pulled back classes restricts the coefficients and the point. -/
theorem map_sum_smul_moduleUnitEvaluation_class {V : C} {U U' : D} (h : U' ⟶ U)
    (p : (g.geometric.L.obj (aW V)).obj.obj (op U)) {n : ℕ} (x : Fin n → I.val.obj (op V))
    (c : Fin n → A'.obj.obj (op U)) :
    (P.obj M).val.map h.op (∑ k, (show (ringCatSheaf B').obj.obj (op _) from φ'.hom.app (op _) (c k)) • (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (x k)))) =
      ∑ k, (show (ringCatSheaf B').obj.obj (op _) from φ'.hom.app (op _) (A'.obj.map h.op (c k))) •
        (moduleUnitEvaluation g P adj ((g.geometric.L.obj (aW V)).obj.map h.op p)
      (cls.val.app (op _) (x k))) := by
  refine (map_sum ((P.obj M).val.map h.op).hom _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  refine (PresheafOfModules.map_smul (P.obj M).val h.op _ _).trans ?_
  refine (congrArg (fun t : B'.obj.obj (op U') =>
    (show (ringCatSheaf B').obj.obj (op U') from t) • (P.obj M).val.map h.op (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (x k))))
    (ConcreteCategory.congr_hom (φ'.hom.naturality h.op) (c k)).symm).trans ?_
  exact congrArg (fun z => (show (ringCatSheaf B').obj.obj (op _) from φ'.hom.app (op _) (A'.obj.map h.op (c k))) • z)
    (moduleUnitEvaluation_restrict g P adj h p _)

/-- A morphism which sends pulled back classes to classes sends combinations of pulled back
classes to the class of the corresponding combination. -/
theorem app_sum_smul_moduleUnitEvaluation_class {M' : SheafOfModules.{w} (ringCatSheaf B')}
    {I' : SheafOfModules.{w} (ringCatSheaf A')}
    (cls' : I' ⟶ (SheafOfModules.restrictScalars.{w}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ')).obj M')
    (θ : P.obj M ⟶ M') {V : C} {U : D} (p : (g.geometric.L.obj (aW V)).obj.obj (op U)) {n : ℕ}
    (x : Fin n → I.val.obj (op V)) (x' : Fin n → I'.val.obj (op U))
    (c : Fin n → A'.obj.obj (op U))
    (hx : ∀ k, θ.val.app (op U) (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (x k))) =
      (show M'.val.obj (op U) from cls'.val.app (op U) (x' k))) :
    θ.val.app (op U) (∑ k, (show (ringCatSheaf B').obj.obj (op _) from φ'.hom.app (op _) (c k)) • (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (x k)))) =
      (show M'.val.obj (op U) from cls'.val.app (op U)
        (∑ k, (show (ringCatSheaf A').obj.obj (op U) from c k) • x' k)) := by
  refine (map_sum (θ.val.app (op U)).hom _ _).trans ?_
  refine Eq.trans ?_ (map_sum (cls'.val.app (op U)).hom _ _).symm
  refine Finset.sum_congr rfl fun k _ => ?_
  refine ((θ.val.app (op U)).hom.map_smul _ _).trans ?_
  refine Eq.trans ?_ ((cls'.val.app (op U)).hom.map_smul _ _).symm
  exact congrArg (fun m : M'.val.obj (op U) => (show (ringCatSheaf B').obj.obj (op _) from φ'.hom.app (op _) (c k)) • m) (hx k)

/-- If every section of a module is locally a class, then every section of its pull-back is
locally a combination of pulled back classes. -/
theorem exists_covering_eq_sum_smul_moduleUnitEvaluation_class [HasBinaryProducts C]
    (hφ' : Sheaf.IsLocallySurjective φ')
    (hsurj : ∀ V (y : M.val.obj (op V)), ∃ R ∈ J V, ∀ ⦃V'⦄ (k : V' ⟶ V), R k →
      ∃ x : I.val.obj (op V'), (show M.val.obj (op V') from cls.val.app (op V') x) =
        M.val.map k.op y)
    (U : D) (z : (P.obj M).val.obj (op U)) :
    ∃ R ∈ K U, ∀ ⦃W⦄ (h : W ⟶ U), R h →
      (P.obj M).val.map h.op z = 0 ∨ ∃ (V : C) (p : (g.geometric.L.obj (aW V)).obj.obj (op W))
        (n : ℕ) (x : Fin n → I.val.obj (op V)) (c : Fin n → A'.obj.obj (op W)),
        (P.obj M).val.map h.op z = ∑ k, (show (ringCatSheaf B').obj.obj (op _) from φ'.hom.app (op _) (c k)) • (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (x k))) := by
  let N := P.obj M
  let Q : ∀ U : D, N.val.obj (op U) → Prop := fun U z =>
    z = 0 ∨ ∃ (V : C) (p : (g.geometric.L.obj (aW V)).obj.obj (op U)) (n : ℕ)
      (x : Fin n → I.val.obj (op V)) (c : Fin n → A'.obj.obj (op U)),
      z = ∑ k, (show (ringCatSheaf B').obj.obj (op _) from φ'.hom.app (op _) (c k)) • (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (x k)))
  have Q_res : ∀ {U U' : D} (h : U' ⟶ U) (z : N.val.obj (op U)), Q U z →
      Q U' (N.val.map h.op z) := by
    rintro U U' h z (rfl | ⟨V, p, n, x, c, rfl⟩)
    · exact Or.inl (map_zero (N.val.map h.op).hom)
    · exact Or.inr ⟨V, _, n, x, _,
        map_sum_smul_moduleUnitEvaluation_class g P adj φ φ' cls h p x c⟩
  have Q_add : ∀ {U : D} (y z : N.val.obj (op U)), Q U y → Q U z → Q U (y + z) := by
    rintro U y z (rfl | ⟨V₁, p₁, n₁, x₁, c₁, rfl⟩) hz₂
    · rwa [zero_add]
    rcases hz₂ with rfl | ⟨V₂, p₂, n₂, x₂, c₂, rfl⟩
    · rw [add_zero]
      exact Or.inr ⟨V₁, p₁, n₁, x₁, c₁, rfl⟩
    obtain ⟨p, hp₁, hp₂⟩ := inversePoint_exists_of_isLimit_binaryFan g.geometric
      (BinaryFan.mk (prod.fst : V₁ ⨯ V₂ ⟶ V₁) prod.snd) (prodIsProd V₁ V₂) p₁ p₂
    refine Or.inr ⟨V₁ ⨯ V₂, p, n₁ + n₂,
      Fin.append (fun k => I.val.map (prod.fst : V₁ ⨯ V₂ ⟶ V₁).op (x₁ k))
        (fun k => I.val.map (prod.snd : V₁ ⨯ V₂ ⟶ V₂).op (x₂ k)),
      Fin.append c₁ c₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have ec : Fin.append c₁ c₂ (Fin.castAdd n₂ k) = c₁ k := Fin.append_left _ _ _
      have ex : moduleUnitEvaluation g P adj p (cls.val.app (op _)
            (Fin.append (fun k => I.val.map (prod.fst : V₁ ⨯ V₂ ⟶ V₁).op (x₁ k))
              (fun k => I.val.map (prod.snd : V₁ ⨯ V₂ ⟶ V₂).op (x₂ k)) (Fin.castAdd n₂ k))) =
          moduleUnitEvaluation g P adj p₁ (cls.val.app (op _) (x₁ k)) := by
        refine (congrArg (fun y : I.val.obj (op (V₁ ⨯ V₂)) =>
          moduleUnitEvaluation g P adj p (cls.val.app (op _) y)) (Fin.append_left _ _ _)).trans ?_
        exact (moduleUnitEvaluation_class_map g P adj φ cls _ p (x₁ k)).trans
          (congrArg (fun q => moduleUnitEvaluation g P adj q (cls.val.app (op _) (x₁ k))) hp₁)
      exact (congrArg₂ (fun (a : A'.obj.obj (op U)) (m : (P.obj M).val.obj (op U)) =>
        (show (ringCatSheaf B').obj.obj (op U) from φ'.hom.app (op U) a) • m) ec ex).symm
    · refine Finset.sum_congr rfl fun k _ => ?_
      have ec : Fin.append c₁ c₂ (Fin.natAdd n₁ k) = c₂ k := Fin.append_right _ _ _
      have ex : moduleUnitEvaluation g P adj p (cls.val.app (op _)
            (Fin.append (fun k => I.val.map (prod.fst : V₁ ⨯ V₂ ⟶ V₁).op (x₁ k))
              (fun k => I.val.map (prod.snd : V₁ ⨯ V₂ ⟶ V₂).op (x₂ k)) (Fin.natAdd n₁ k))) =
          moduleUnitEvaluation g P adj p₂ (cls.val.app (op _) (x₂ k)) := by
        refine (congrArg (fun y : I.val.obj (op (V₁ ⨯ V₂)) =>
          moduleUnitEvaluation g P adj p (cls.val.app (op _) y)) (Fin.append_right _ _ _)).trans ?_
        exact (moduleUnitEvaluation_class_map g P adj φ cls _ p (x₂ k)).trans
          (congrArg (fun q => moduleUnitEvaluation g P adj q (cls.val.app (op _) (x₂ k))) hp₂)
      exact (congrArg₂ (fun (a : A'.obj.obj (op U)) (m : (P.obj M).val.obj (op U)) =>
        (show (ringCatSheaf B').obj.obj (op U) from φ'.hom.app (op U) a) • m) ec ex).symm
  let Loc : ∀ U : D, N.val.obj (op U) → Prop := fun U z =>
    ∃ R ∈ K U, ∀ ⦃W⦄ (h : W ⟶ U), R h → Q W (N.val.map h.op z)
  have map_comp_N : ∀ {U V W : D} (h : W ⟶ V) (h' : V ⟶ U) (z : N.val.obj (op U)),
      N.val.presheaf.map (h ≫ h').op z =
        N.val.presheaf.map h.op (N.val.presheaf.map h'.op z) := by
    intro U V W h h' z
    rw [op_comp, CategoryTheory.Functor.map_comp]
    rfl
  let S : SheafOfModules.Submodule N :=
    { obj := fun U =>
        { carrier := {z | Loc U.unop z}
          zero_mem' := ⟨⊤, K.top_mem _, fun W h _ => Or.inl (map_zero (N.val.map h.op).hom)⟩
          add_mem' := by
            rintro y z ⟨R₁, hR₁, h₁⟩ ⟨R₂, hR₂, h₂⟩
            refine ⟨R₁ ⊓ R₂, K.intersection_covering hR₁ hR₂, fun W h hh => ?_⟩
            have e : N.val.map h.op (y + z) = N.val.map h.op y + N.val.map h.op z :=
              map_add (N.val.map h.op).hom y z
            exact e ▸ Q_add _ _ (h₁ h hh.1) (h₂ h hh.2)
          smul_mem' := by
            rintro s z ⟨R, hR, h₁⟩
            have hs : Presheaf.imageSieve φ'.hom (U := U.unop) s ∈ K U.unop := by
              have := hφ'
              exact Presheaf.imageSieve_mem K φ'.hom s
            refine ⟨R ⊓ Presheaf.imageSieve φ'.hom (U := U.unop) s,
              K.intersection_covering hR hs, fun W h hh => ?_⟩
            obtain ⟨c, hc⟩ := hh.2
            have e : N.val.map h.op (s • z) = (show (ringCatSheaf B').obj.obj (op _) from φ'.hom.app (op _) (c)) • N.val.map h.op z := by
              refine (PresheafOfModules.map_smul N.val h.op _ _).trans ?_
              exact congrArg (fun t : B'.obj.obj (op W) =>
                (show (ringCatSheaf B').obj.obj (op W) from t) • N.val.map h.op z) hc.symm
            rw [e]
            rcases h₁ h hh.1 with h0 | ⟨V, p, n, x, d, hd⟩
            · exact Or.inl ((congrArg (fun m : N.val.obj (op W) =>
                (show (ringCatSheaf B').obj.obj (op W) from φ'.hom.app (op W) c) • m)
                h0).trans (smul_zero _))
            · refine Or.inr ⟨V, p, n, x, fun k => c * d k, ?_⟩
              refine (congrArg (fun m : N.val.obj (op W) =>
                (show (ringCatSheaf B').obj.obj (op W) from φ'.hom.app (op W) c) • m) hd).trans
                (Finset.smul_sum.trans (Finset.sum_congr rfl fun k _ => ?_))
              refine (smul_smul _ _ _).trans ?_
              exact congrArg (fun t : B'.obj.obj (op W) =>
                (show (ringCatSheaf B').obj.obj (op W) from t) •
                  moduleUnitEvaluation g P adj p (cls.val.app (op _) (x k)))
                (map_mul (φ'.hom.app (op W)).hom c (d k)).symm }
      map := by
        intro U U' f z hz
        obtain ⟨R, hR, h₁⟩ := hz
        refine ⟨R.pullback f.unop, K.pullback_stable f.unop hR, fun W h hh => ?_⟩
        have e : N.val.presheaf.map (h ≫ f.unop).op z =
            N.val.presheaf.map h.op (N.val.presheaf.map f z) := map_comp_N h f.unop z
        exact e ▸ h₁ (h ≫ f.unop) hh
      isSheaf := by
        intro U z hz
        refine exists_covering_of_covering K hz
          (fun {W} h => Q W (N.val.map h.op z)) (fun V₁ v₁ hv₁ => ?_)
        obtain ⟨R, hR, h₁⟩ := hv₁
        refine ⟨R, hR, fun W h hh => ?_⟩
        have e : N.val.presheaf.map (h ≫ v₁).op z =
            N.val.presheaf.map h.op (N.val.presheaf.map v₁.op z) := map_comp_N h v₁ z
        exact e.symm ▸ h₁ h hh }
  have mem_S : ∀ {V : C} {U : D} (p : (g.geometric.L.obj (aW V)).obj.obj (op U))
      (x : I.val.obj (op V)), (moduleUnitEvaluation g P adj p
      (cls.val.app (op _) (x))) ∈ S.obj (op U) := by
    intro V U p x
    refine ⟨⊤, K.top_mem _, fun W h _ => Or.inr ⟨V, (g.geometric.L.obj (aW V)).obj.map h.op p, 1,
      fun _ => x, fun _ => 1, ?_⟩⟩
    rw [Fin.sum_univ_one]
    have e : (show (ringCatSheaf B').obj.obj (op _) from φ'.hom.app (op _) ((1 : A'.obj.obj (op W)))) = (1 : (ringCatSheaf B').obj.obj (op W)) :=
      map_one (φ'.hom.app (op W)).hom
    rw [e, one_smul]
    exact moduleUnitEvaluation_restrict g P adj h p _
  refine mem_of_moduleUnitEvaluation_mem g P adj S (fun V y => ?_) U z
  obtain ⟨R, hR, h₁⟩ := hsurj V y
  refine ⟨R, hR, fun V' k hk U p => ?_⟩
  obtain ⟨x, hx⟩ := h₁ k hk
  exact (congrArg (fun m : M.val.obj (op V') => moduleUnitEvaluation g P adj p m) hx) ▸ mem_S p x

end HodgeAtoms
