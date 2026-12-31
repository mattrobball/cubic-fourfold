module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.unit_evaluation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.class_combinations
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.kernel_point_forms
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.vanishing_combinations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import StacksFrontier.CategoryTheory.Sites.Modules.LocallyBijective

/-!
# A criterion for a conormal base-change map to be an isomorphism

On arbitrary sites: the map of conormal modules induced by a map of kernels of ring sheaves along a
ringed geometric morphism is an isomorphism when the ring map is locally flat and locally generates
the new kernel from the old one.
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

/-- Under the hypotheses of the criterion, the map of module pull-backs is injective on
sections. -/
theorem eq_zero_of_app_eq_zero_of_flat_of_kernel_generated [HasBinaryProducts C]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {B A : Sheaf J CommRingCat.{w}} {B' A' : Sheaf K CommRingCat.{w}}
    (g : Sheaf.RingedToposMorphism B B') (φ : A ⟶ B) (φ' : A' ⟶ B')
    (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    (hφ' : Sheaf.IsLocallySurjective φ')
    {I : SheafOfModules.{w} (ringCatSheaf A)} {I' : SheafOfModules.{w} (ringCatSheaf A')}
    (j : I ⟶ SheafOfModules.unit (ringCatSheaf A))
    (j' : I' ⟶ SheafOfModules.unit (ringCatSheaf A'))
    (hz : ∀ V x, φ.hom.app V (j.val.app V x) = 0)
    (hr' : ∀ U (r : A'.obj.obj U), φ'.hom.app U r = 0 → ∃ x, j'.val.app U x = r)
    {M : SheafOfModules.{w} (ringCatSheaf B)} {M' : SheafOfModules.{w} (ringCatSheaf B')}
    (cls : I ⟶ (SheafOfModules.restrictScalars.{w}
      ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ)).obj M)
    (cls' : I' ⟶ (SheafOfModules.restrictScalars.{w}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ')).obj M')
    (hsurj : ∀ V (y : M.val.obj (op V)), ∃ R ∈ J V, ∀ ⦃V'⦄ (k : V' ⟶ V), R k →
      ∃ x : I.val.obj (op V'), (show M.val.obj (op V') from cls.val.app (op V') x) =
        M.val.map k.op y)
    (hsq : ∀ V (x : I.val.obj (op V)),
      (show A.obj.obj (op V) from j.val.app (op V) x) ∈
          (RingHom.ker (φ.hom.app (op V)).hom) ^ 2 →
        (show M.val.obj (op V) from cls.val.app (op V) x) = 0)
    (hsq' : ∀ U (x : I'.val.obj (op U)),
      (show M'.val.obj (op U) from cls'.val.app (op U) x) = 0 →
        ∃ R ∈ K U, ∀ ⦃U'⦄ (k : U' ⟶ U), R k →
          A'.obj.map k.op (show A'.obj.obj (op U) from j'.val.app (op U) x) ∈
            (RingHom.ker (φ'.hom.app (op U')).hom) ^ 2)
    (P : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf B'))
    (adj : P ⊣ Sheaf.moduleDirectImage g)
    (θ : P.obj M ⟶ M')
    (hθ : ∀ V U (p : (g.geometric.L.obj (aW V)).obj.obj (op U)) (x : I.val.obj (op V))
        (x' : I'.val.obj (op U)),
      (show A'.obj.obj (op U) from j'.val.app (op U) x') =
          cotangentPulledBackRingSections g.geometric a p (j.val.app (op V) x) →
        evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj M') g.geometric p
          (((adj.homEquiv _ _ θ).val.app (op V)) (cls.val.app (op V) x)) =
        (show M'.val.obj (op U) from cls'.val.app (op U) x'))
    (gen : ∀ U (d : A'.obj.obj (op U)), φ'.hom.app (op U) d = 0 →
      ∃ R ∈ K U, ∀ ⦃W⦄ (h : W ⟶ U), R h →
        ∃ (V : C) (p : (g.geometric.L.obj (aW V)).obj.obj (op W)) (n : ℕ)
          (r : Fin n → A.obj.obj (op V)) (c : Fin n → A'.obj.obj (op W)),
          (∀ k, φ.hom.app (op V) (r k) = 0) ∧
          A'.obj.map h.op d =
            ∑ k, c k * cotangentPulledBackRingSections g.geometric a p (r k))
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
    (U : D) (z : (P.obj M).val.obj (op U)) (hz₀ : θ.val.app (op U) z = 0) : z = 0 := by
  have sep : ∀ (U : D) (z : (P.obj M).val.obj (op U)) (R : Sieve U), R ∈ K U →
      (∀ ⦃W⦄ (h : W ⟶ U), R h → (P.obj M).val.map h.op z = 0) → z = 0 := by
    intro U z R hR h₀
    have hN : Presieve.IsSheaf K ((P.obj M).val.presheaf ⋙ forget AddCommGrpCat) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (GrothendieckTopology.HasSheafCompose.isSheaf _ (P.obj M).isSheaf)
    exact (hN R hR).isSeparatedFor.ext fun W h hh =>
      (h₀ h hh).trans (map_zero ((P.obj M).val.map h.op).hom).symm
  have map_comp_N : ∀ {U V W : D} (h : W ⟶ V) (h' : V ⟶ U) (z : (P.obj M).val.obj (op U)),
      (P.obj M).val.map (h ≫ h').op z = (P.obj M).val.map h.op ((P.obj M).val.map h'.op z) := by
    intro U V W h h' z
    have e : (P.obj M).val.presheaf.map (h ≫ h').op z =
        (P.obj M).val.presheaf.map h.op ((P.obj M).val.presheaf.map h'.op z) := by
      rw [op_comp, CategoryTheory.Functor.map_comp]
      rfl
    exact e
  obtain ⟨R, hR, hloc⟩ :=
    exists_covering_eq_sum_smul_moduleUnitEvaluation_class g P adj φ φ' cls hφ' hsurj U z
  obtain ⟨R', hR', h'⟩ := exists_covering_of_covering K hR
    (fun {W} h => (P.obj M).val.map h.op z = 0) (fun W h hh => by
    have hθz : θ.val.app (op W) ((P.obj M).val.map h.op z) = 0 :=
      (PresheafOfModules.naturality_apply θ.val h.op z).trans
        ((congrArg (M'.val.map h.op) hz₀).trans (map_zero (M'.val.map h.op).hom))
    rcases hloc h hh with h0 | ⟨V, p, n, x, c, hzc⟩
    · refine ⟨⊤, K.top_mem _, fun W' k _ => ?_⟩
      exact (map_comp_N k h z).trans
        ((congrArg ((P.obj M).val.map k.op) h0).trans (map_zero ((P.obj M).val.map k.op).hom))
    have lift : ∀ k, ∃ x' : I'.val.obj (op W),
        (show A'.obj.obj (op W) from j'.val.app (op W) x') =
          cotangentPulledBackRingSections g.geometric a p (j.val.app (op V) (x k)) := by
      intro k
      refine hr' _ _ ?_
      have sqr : φ'.hom.app (op W)
          (cotangentPulledBackRingSections g.geometric a p (j.val.app (op V) (x k))) =
          cotangentPulledBackRingSections g.geometric g.structureMap p
            (φ.hom.app (op V) (j.val.app (op V) (x k))) :=
        RingHom.congr_fun
          (cotangentPulledBackRingSections_square g.geometric φ φ' a g.structureMap comm p) _
      exact sqr.trans ((congrArg (cotangentPulledBackRingSections g.geometric g.structureMap p)
        (hz _ _)).trans (map_zero _))
    choose x' hx' using lift
    have hcls : (show M'.val.obj (op W) from cls'.val.app (op W)
        (∑ k, (show (ringCatSheaf A').obj.obj (op W) from c k) • x' k)) = 0 := by
      refine (app_sum_smul_moduleUnitEvaluation_class g P adj φ φ' cls cls' θ p x x' c
        (fun k => (moduleUnitEvaluation_hom g P adj θ p _).trans
          (hθ V W p (x k) (x' k) (hx' k)))).symm.trans ?_
      exact (congrArg (θ.val.app (op W)) hzc.symm).trans hθz
    have hj : (show A'.obj.obj (op W) from j'.val.app (op W)
        (∑ k, (show (ringCatSheaf A').obj.obj (op W) from c k) • x' k)) =
        ∑ k, c k * cotangentPulledBackRingSections g.geometric a p (j.val.app (op V) (x k)) := by
      refine (map_sum (j'.val.app (op W)).hom _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
      refine ((j'.val.app (op W)).hom.map_smul _ _).trans ?_
      exact congrArg (fun q : A'.obj.obj (op W) => c k * q) (hx' k)
    obtain ⟨R₁, hR₁, h₁⟩ := hsq' W _ hcls
    refine exists_covering_of_covering K hR₁
      (fun {W'} k => (P.obj M).val.map (k ≫ h).op z = 0) (fun W₁ k₁ hk₁ => ?_)
    have hd := h₁ k₁ hk₁
    rw [hj] at hd
    obtain ⟨R₂, hR₂, h₂⟩ := exists_covering_pulledBack_sq_of_mem_sq g.geometric a φ φ' gen
      W₁ _ hd
    refine exists_covering_of_covering K hR₂
      (fun {W'} k => (P.obj M).val.map ((k ≫ k₁) ≫ h).op z = 0) (fun W₂ k₂ hk₂ => ?_)
    let p₂ := (g.geometric.L.obj (aW V)).obj.map k₂.op
      ((g.geometric.L.obj (aW V)).obj.map k₁.op p)
    let c₂ : Fin n → A'.obj.obj (op W₂) := fun k => A'.obj.map k₂.op (A'.obj.map k₁.op (c k))
    have res_form : ∀ {U U' : D} (h : U' ⟶ U) (q : (g.geometric.L.obj (aW V)).obj.obj (op U))
        (c : Fin n → A'.obj.obj (op U)),
        A'.obj.map h.op (∑ k, c k * cotangentPulledBackRingSections g.geometric a q
            (j.val.app (op V) (x k))) =
          ∑ k, A'.obj.map h.op (c k) * cotangentPulledBackRingSections g.geometric a
            ((g.geometric.L.obj (aW V)).obj.map h.op q) (j.val.app (op V) (x k)) := by
      intro U U' h q c
      refine (map_sum (A'.obj.map h.op).hom _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
      have res : A'.obj.map h.op
            (cotangentPulledBackRingSections g.geometric a q (j.val.app (op V) (x k))) =
          cotangentPulledBackRingSections g.geometric a
            ((g.geometric.L.obj (aW V)).obj.map h.op q) (j.val.app (op V) (x k)) := by
        have e : ∀ {U : D} (q : (g.geometric.L.obj (aW V)).obj.obj (op U)),
            cotangentPulledBackRingSections g.geometric a q (j.val.app (op V) (x k)) =
              a.hom.app (op U) (cotangentPulledBackRingSections g.geometric (𝟙 _) q
                (j.val.app (op V) (x k))) := by
          intro U q
          exact (RingHom.congr_fun (cotangentPulledBackRingSections_square g.geometric (𝟙 A) a
            (𝟙 ((Sheaf.ringedInverseImage g.geometric).obj A)) a
            (by rw [CategoryTheory.Functor.map_id]) q) _).symm
        have key := pulledBackRingSections_restrict g.geometric A (𝟙 V) h q
          ((g.geometric.L.obj (aW V)).obj.map h.op q)
          (by simp only [CategoryTheory.Functor.map_id, NatTrans.id_app]; rfl)
          (j.val.app (op V) (x k))
        rw [op_id, CategoryTheory.Functor.map_id] at key
        rw [e, e]
        exact (ConcreteCategory.congr_hom (a.hom.naturality h.op) _).symm.trans
          (congrArg (a.hom.app (op U')) key)
      exact (map_mul (A'.obj.map h.op).hom _ _).trans (congrArg _ res)
    have hrel : A'.obj.map k₂.op (A'.obj.map k₁.op
        (∑ k, c k * cotangentPulledBackRingSections g.geometric a p (j.val.app (op V) (x k)))) =
        ∑ k, c₂ k * cotangentPulledBackRingSections g.geometric a p₂ (j.val.app (op V) (x k)) :=
      (congrArg (A'.obj.map k₂.op) (res_form k₁ p c)).trans (res_form k₂ _ _)
    have hz₂ : (P.obj M).val.map (k₂ ≫ k₁ ≫ h).op z = ∑ k,
        (show (ringCatSheaf B').obj.obj (op W₂) from φ'.hom.app (op W₂) (c₂ k)) •
          moduleUnitEvaluation g P adj p₂ (cls.val.app (op V) (x k)) := by
      refine (map_comp_N k₂ (k₁ ≫ h) z).trans
        ((congrArg ((P.obj M).val.map k₂.op) (map_comp_N k₁ h z)).trans ?_)
      refine (congrArg (fun m => (P.obj M).val.map k₂.op ((P.obj M).val.map k₁.op m)) hzc).trans ?_
      refine (congrArg ((P.obj M).val.map k₂.op)
        (map_sum_smul_moduleUnitEvaluation_class g P adj φ φ' cls k₁ p x c)).trans ?_
      exact map_sum_smul_moduleUnitEvaluation_class g P adj φ φ' cls k₂ _ x _
    have fin : ∀ (V₃ : C) (p₃ : (g.geometric.L.obj (aW V₃)).obj.obj (op W₂)) (m : ℕ)
        (s : Fin m → A.obj.obj (op V₃)) (e : Fin m → A'.obj.obj (op W₂)),
        (∀ k, s k ∈ (RingHom.ker (φ.hom.app (op V₃)).hom) ^ 2) →
        ∑ k, c₂ k * cotangentPulledBackRingSections g.geometric a p₂ (j.val.app (op V) (x k)) =
          ∑ k, e k * cotangentPulledBackRingSections g.geometric a p₃ (s k) →
        ∃ R ∈ K W₂, ∀ ⦃W'⦄ (k : W' ⟶ W₂), R k →
          (P.obj M).val.map (((k ≫ k₂) ≫ k₁) ≫ h).op z = 0 := by
      intro V₃ p₃ m s e hs heq
      obtain ⟨R₃, hR₃, h₃⟩ := exists_covering_sum_smul_moduleUnitEvaluation_class_eq_zero
        g φ φ' a comm j cls hsq P adj flat W₂ V p₂ n x c₂ V₃ p₃ m s e hs heq
      refine ⟨R₃, hR₃, fun W' k hk => ?_⟩
      rw [show ((k ≫ k₂) ≫ k₁) ≫ h = k ≫ (k₂ ≫ k₁ ≫ h) by simp only [Category.assoc]]
      exact (map_comp_N k (k₂ ≫ k₁ ≫ h) z).trans
        ((congrArg ((P.obj M).val.map k.op) hz₂).trans (h₃ k hk))
    rcases h₂ k₂ hk₂ with h0 | ⟨V₃, p₃, m, s, e, hs, he⟩
    · refine fin V p₂ 0 Fin.elim0 Fin.elim0 (fun k => k.elim0) ?_
      rw [Fin.sum_univ_zero]
      exact hrel.symm.trans h0
    · exact fin V₃ p₃ m s e hs (hrel.symm.trans he))
  exact sep U z R' hR' h'

set_option backward.isDefEq.respectTransparency false in
/-- The map of conormal modules along a ringed geometric morphism is an isomorphism if, locally,
every relation with coefficients pulled back from the old ring is a consequence of relations over
the old ring, and the new kernel is generated by the pulled back old kernel. -/
theorem isIso_of_flat_of_kernel_generated [HasBinaryProducts C]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {B A : Sheaf J CommRingCat.{w}} {B' A' : Sheaf K CommRingCat.{w}}
    (g : Sheaf.RingedToposMorphism B B') (φ : A ⟶ B) (φ' : A' ⟶ B')
    (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    (hφ' : Sheaf.IsLocallySurjective φ')
    {I : SheafOfModules.{w} (ringCatSheaf A)} {I' : SheafOfModules.{w} (ringCatSheaf A')}
    (j : I ⟶ SheafOfModules.unit (ringCatSheaf A))
    (j' : I' ⟶ SheafOfModules.unit (ringCatSheaf A'))
    (hz : ∀ V x, φ.hom.app V (j.val.app V x) = 0)
    (hr : ∀ V (r : A.obj.obj V), φ.hom.app V r = 0 → ∃ x, j.val.app V x = r)
    (hz' : ∀ U x, φ'.hom.app U (j'.val.app U x) = 0)
    (hi' : ∀ U, Function.Injective (j'.val.app U))
    (hr' : ∀ U (r : A'.obj.obj U), φ'.hom.app U r = 0 → ∃ x, j'.val.app U x = r)
    {M : SheafOfModules.{w} (ringCatSheaf B)} {M' : SheafOfModules.{w} (ringCatSheaf B')}
    (cls : I ⟶ (SheafOfModules.restrictScalars.{w}
      ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ)).obj M)
    (cls' : I' ⟶ (SheafOfModules.restrictScalars.{w}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ')).obj M')
    (hsurj : ∀ V (y : M.val.obj (op V)), ∃ R ∈ J V, ∀ ⦃V'⦄ (k : V' ⟶ V), R k →
      ∃ x : I.val.obj (op V'), (show M.val.obj (op V') from cls.val.app (op V') x) =
        M.val.map k.op y)
    (hsq : ∀ V (x : I.val.obj (op V)),
      (show A.obj.obj (op V) from j.val.app (op V) x) ∈
          (RingHom.ker (φ.hom.app (op V)).hom) ^ 2 →
        (show M.val.obj (op V) from cls.val.app (op V) x) = 0)
    (hsurj' : ∀ U (y : M'.val.obj (op U)), ∃ R ∈ K U, ∀ ⦃U'⦄ (k : U' ⟶ U), R k →
      ∃ x : I'.val.obj (op U'), (show M'.val.obj (op U') from cls'.val.app (op U') x) =
        M'.val.map k.op y)
    (hsq' : ∀ U (x : I'.val.obj (op U)),
      (show M'.val.obj (op U) from cls'.val.app (op U) x) = 0 →
        ∃ R ∈ K U, ∀ ⦃U'⦄ (k : U' ⟶ U), R k →
          A'.obj.map k.op (show A'.obj.obj (op U) from j'.val.app (op U) x) ∈
            (RingHom.ker (φ'.hom.app (op U')).hom) ^ 2)
    (P : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf B'))
    (adj : P ⊣ Sheaf.moduleDirectImage g)
    (θ : P.obj M ⟶ M')
    (hθ : ∀ V U (p : (g.geometric.L.obj (aW V)).obj.obj (op U)) (x : I.val.obj (op V))
        (x' : I'.val.obj (op U)),
      (show A'.obj.obj (op U) from j'.val.app (op U) x') =
          cotangentPulledBackRingSections g.geometric a p (j.val.app (op V) x) →
        evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj M') g.geometric p
          (((adj.homEquiv _ _ θ).val.app (op V)) (cls.val.app (op V) x)) =
        (show M'.val.obj (op U) from cls'.val.app (op U) x'))
    (gen : ∀ U (d : A'.obj.obj (op U)), φ'.hom.app (op U) d = 0 →
      ∃ R ∈ K U, ∀ ⦃W⦄ (h : W ⟶ U), R h →
        ∃ (V : C) (p : (g.geometric.L.obj (aW V)).obj.obj (op W)) (n : ℕ)
          (r : Fin n → A.obj.obj (op V)) (c : Fin n → A'.obj.obj (op W)),
          (∀ k, φ.hom.app (op V) (r k) = 0) ∧
          A'.obj.map h.op d =
            ∑ k, c k * cotangentPulledBackRingSections g.geometric a p (r k))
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
          ∀ l, ∑ k, α k l * A.obj.map f.op (r k) = 0) :
    IsIso θ := by
  have inj : ∀ (U : D) (z : (P.obj M).val.obj (op U)), θ.val.app (op U) z = 0 → z = 0 :=
    fun U z h => eq_zero_of_app_eq_zero_of_flat_of_kernel_generated g φ φ' a comm hφ' j j' hz
      hr' cls cls' hsurj hsq hsq' P adj θ hθ gen flat U z h
  have hinjθ : PresheafOfModules.IsLocallyInjective K θ.val := by
    refine Presheaf.isLocallyInjective_of_injective K _ fun U => ?_
    intro y z hyz
    have h : θ.val.app U (y - z) = 0 := by
      have e : θ.val.app U (y - z) = θ.val.app U y - θ.val.app U z :=
        map_sub (θ.val.app U).hom y z
      rw [e]
      exact sub_eq_zero.mpr hyz
    exact sub_eq_zero.mp (inj U.unop _ h)
  have hsurjθ : PresheafOfModules.IsLocallySurjective K θ.val := by
    refine ⟨fun {U} y => ?_⟩
    let y' : M'.val.obj (op U) := y
    have map_comp_M : ∀ {U V W : D} (h : W ⟶ V) (h' : V ⟶ U) (z : M'.val.obj (op U)),
        M'.val.presheaf.map (h ≫ h').op z =
          M'.val.presheaf.map h.op (M'.val.presheaf.map h'.op z) := by
      intro U V W h h' z
      rw [op_comp, CategoryTheory.Functor.map_comp]
      rfl
    obtain ⟨R, hR, h₁⟩ := hsurj' U y'
    obtain ⟨R', hR', h'⟩ := exists_covering_of_covering K hR
      (fun {W} h => ∃ z : (P.obj M).val.obj (op W),
        θ.val.app (op W) z = M'.val.presheaf.map h.op y')
      (fun W h hh => by
      obtain ⟨x, hx⟩ := h₁ h hh
      obtain ⟨R₂, hR₂, h₂⟩ := gen W (j'.val.app (op W) x) (hz' (op W) x)
      refine ⟨R₂, hR₂, fun W' k hk => ?_⟩
      obtain ⟨V, p, n, r, c, hr₀, hd⟩ := h₂ k hk
      choose xk hxk using fun i => hr (op V) (r i) (hr₀ i)
      have lift : ∀ i, ∃ x' : I'.val.obj (op W'),
          (show A'.obj.obj (op W') from j'.val.app (op W') x') =
            cotangentPulledBackRingSections g.geometric a p (j.val.app (op V) (xk i)) := by
        intro i
        refine hr' _ _ ?_
        have sqr : φ'.hom.app (op W')
            (cotangentPulledBackRingSections g.geometric a p (j.val.app (op V) (xk i))) =
            cotangentPulledBackRingSections g.geometric g.structureMap p
              (φ.hom.app (op V) (j.val.app (op V) (xk i))) :=
          RingHom.congr_fun
            (cotangentPulledBackRingSections_square g.geometric φ φ' a g.structureMap comm p) _
        exact sqr.trans ((congrArg (cotangentPulledBackRingSections g.geometric g.structureMap p)
          (hz _ _)).trans (map_zero _))
      choose x' hx' using lift
      have hxx : I'.val.map k.op x =
          ∑ i, (show (ringCatSheaf A').obj.obj (op W') from c i) • x' i := by
        apply hi' (op W')
        refine (PresheafOfModules.naturality_apply j'.val k.op x).trans (hd.trans ?_)
        refine Eq.trans ?_ (map_sum (j'.val.app (op W')).hom _ _).symm
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Eq.trans ?_ ((j'.val.app (op W')).hom.map_smul _ _).symm
        refine congrArg (fun q : A'.obj.obj (op W') => c i * q) ?_
        exact (congrArg (cotangentPulledBackRingSections g.geometric a p) (hxk i)).symm.trans
          (hx' i).symm
      refine ⟨∑ i, (show (ringCatSheaf B').obj.obj (op W') from φ'.hom.app (op W') (c i)) •
        moduleUnitEvaluation g P adj p (cls.val.app (op V) (xk i)), ?_⟩
      refine (app_sum_smul_moduleUnitEvaluation_class g P adj φ φ' cls cls' θ p xk x' c
        (fun i => (moduleUnitEvaluation_hom g P adj θ p _).trans
          (hθ V W' p (xk i) (x' i) (hx' i)))).trans ?_
      refine (congrArg (fun q => (show M'.val.obj (op W') from cls'.val.app (op W') q))
        hxx.symm).trans ?_
      have e1 : (show M'.val.obj (op W') from cls'.val.app (op W') (I'.val.map k.op x)) =
          M'.val.map k.op (show M'.val.obj (op W) from cls'.val.app (op W) x) :=
        PresheafOfModules.naturality_apply cls'.val k.op x
      refine e1.trans ((congrArg (M'.val.map k.op) hx).trans ?_)
      exact (map_comp_M k h y').symm)
    refine K.superset_covering (fun W h hh => ?_) hR'
    exact h' h hh
  exact Stacks.SheafOfModules.isIso_of_isLocallyBijective θ

end HodgeAtoms
