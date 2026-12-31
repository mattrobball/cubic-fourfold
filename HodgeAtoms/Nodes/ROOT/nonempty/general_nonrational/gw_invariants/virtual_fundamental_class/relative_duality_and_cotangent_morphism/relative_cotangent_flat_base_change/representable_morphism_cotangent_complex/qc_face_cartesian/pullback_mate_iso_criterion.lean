module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_local_unit_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.inverse_image_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import Mathlib.CategoryTheory.Sites.LocallyBijective

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

section Restriction

variable {E : Type w} [SmallCategory E] {L : GrothendieckTopology E} {A : Sheaf L RingCat.{w}}

/-- Restriction of a section of a sheaf of modules, typed in the module of sections. -/
private noncomputable abbrev modRes (M : SheafOfModules.{w} A) {U U' : E} (f : U' ⟶ U)
    (x : M.val.obj (op U)) : M.val.obj (op U') :=
  M.val.map f.op x

/-- Restricting twice is restricting along the composite. -/
private theorem modRes_comp (M : SheafOfModules.{w} A) {U U' U'' : E} (f : U' ⟶ U)
    (f' : U'' ⟶ U') (x : M.val.obj (op U)) :
    modRes M (f' ≫ f) x = modRes M f' (modRes M f x) :=
  ConcreteCategory.congr_hom (M.val.presheaf.map_comp f.op f'.op) x

/-- Restriction of a finite combination of sections. -/
private theorem modRes_linearCombination (M : SheafOfModules.{w} A) {U U' : E} (f : U' ⟶ U)
    {I : Type w} (x : I → M.val.obj (op U)) (d : I →₀ A.obj.obj (op U)) :
    modRes M f (Finsupp.linearCombination (A.obj.obj (op U)) x d) =
      Finsupp.linearCombination (A.obj.obj (op U')) (fun i => modRes M f (x i))
        (Finsupp.mapRange (A.obj.map f.op).hom (map_zero _) d) := by
  induction d using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapRange_zero, map_zero, map_zero]
    exact map_zero (M.val.map f.op).hom
  | add a b ha hb =>
    rw [Finsupp.mapRange_add (map_add _),
      map_add (Finsupp.linearCombination _ (fun i => modRes M f (x i))), ← ha, ← hb,
      map_add (Finsupp.linearCombination _ x)]
    exact map_add (M.val.map f.op).hom _ _
  | single i c =>
    rw [Finsupp.mapRange_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    exact M.val.map_smul f.op c (x i)

/-- Membership in a span is preserved by restriction. -/
private theorem modRes_mem_span (M : SheafOfModules.{w} A) {U U' : E} (f : U' ⟶ U)
    {I : Type w} (x : I → M.val.obj (op U)) (z : M.val.obj (op U))
    (hz : z ∈ Submodule.span (A.obj.obj (op U)) (Set.range x)) :
    modRes M f z ∈ Submodule.span (A.obj.obj (op U'))
      (Set.range fun i => modRes M f (x i)) := by
  obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  exact Finsupp.mem_span_range_iff_exists_finsupp.2
    ⟨_, (modRes_linearCombination M f x d).symm⟩

end Restriction

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- Every section of the pullback is locally a combination of values of pulled back
sections at one generalized point. -/
private theorem exists_local_pointUnit_span [HasBinaryProducts C] (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf R)) (U : D)
    (z : ((modulePullback R S φ).obj N).val.obj (op U)) :
    ∃ T ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), T f →
      ∃ (W : C) (p : (φ.geometric.L.obj
          ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U')),
        modRes ((modulePullback R S φ).obj N) f z ∈
          Submodule.span ((ringCatSheaf S).obj.obj (op U'))
            (Set.range fun m : N.val.obj (op W) => modulePullbackPointValue φ N p m) := by
  let P := (modulePullback R S φ).obj N
  let Pred : ∀ V : D, P.val.obj (op V) → Prop := fun V y =>
    ∃ (W : C) (p : (φ.geometric.L.obj
        ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V)),
      y ∈ Submodule.span ((ringCatSheaf S).obj.obj (op V))
        (Set.range fun m : N.val.obj (op W) => modulePullbackPointValue φ N p m)
  let Loc : ∀ V : D, P.val.obj (op V) → Prop := fun V y =>
    ∃ T ∈ K V, ∀ ⦃V' : D⦄ (f : V' ⟶ V), T f → Pred V' (modRes P f y)
  show Loc U z
  have Pred_res : ∀ {V V' : D} (f : V' ⟶ V) (y : P.val.obj (op V)), Pred V y →
      Pred V' (modRes P f y) := by
    rintro V V' f y ⟨W, p, hy⟩
    refine ⟨W, (φ.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map f.op p, ?_⟩
    have h := modRes_mem_span P f _ y hy
    have e : (fun m : N.val.obj (op W) => modRes P f (modulePullbackPointValue φ N p m)) =
        fun m => modulePullbackPointValue φ N ((φ.geometric.L.obj
          ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map f.op p) m :=
      funext fun m => (modulePullbackPointValue_restrict φ N f p m).symm
    rw [e] at h
    exact h
  have Pred_add : ∀ {V : D} (x y : P.val.obj (op V)), Pred V x → Pred V y → Pred V (x + y) := by
    rintro V x y ⟨W₁, p₁, hx⟩ ⟨W₂, p₂, hy⟩
    obtain ⟨p, h1, h2⟩ := inverseImage_point_pair φ.geometric p₁ p₂
    refine ⟨W₁ ⨯ W₂, p, Submodule.add_mem _ ?_ ?_⟩
    · refine Submodule.span_le.2 ?_ hx
      rintro _ ⟨m, rfl⟩
      refine Submodule.subset_span ⟨modRes N prod.fst m, ?_⟩
      exact (modulePullbackPointValue_map φ N _ p m).trans (congrArg (fun t => modulePullbackPointValue φ N t m) h1)
    · refine Submodule.span_le.2 ?_ hy
      rintro _ ⟨m, rfl⟩
      refine Submodule.subset_span ⟨modRes N prod.snd m, ?_⟩
      exact (modulePullbackPointValue_map φ N _ p m).trans (congrArg (fun t => modulePullbackPointValue φ N t m) h2)
  have hpts : ∀ V : D, ∃ T ∈ K V, ∀ ⦃V' : D⦄ (f : V' ⟶ V), T f →
      ∃ W : C, Nonempty ((φ.geometric.L.obj
        ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V')) := by
    intro V
    obtain ⟨T, hT, h⟩ := (ringedInverseImage_sections_locally_pulledBack φ.geometric R).1 V 0
    refine ⟨T, hT, fun V' f hf => ?_⟩
    obtain ⟨W, p, -, -⟩ := h f hf
    exact ⟨W, ⟨p⟩⟩
  have Loc_zero : ∀ V : D, Loc V 0 := by
    intro V
    obtain ⟨T, hT, h⟩ := hpts V
    refine ⟨T, hT, fun V' f hf => ?_⟩
    obtain ⟨W, ⟨p⟩⟩ := h f hf
    have h0 : modRes P f 0 = 0 := map_zero (P.val.map f.op).hom
    exact ⟨W, p, by rw [h0]; exact Submodule.zero_mem _⟩
  have Loc_add : ∀ {V : D} (x y : P.val.obj (op V)), Loc V x → Loc V y → Loc V (x + y) := by
    rintro V x y ⟨T₁, hT₁, h₁⟩ ⟨T₂, hT₂, h₂⟩
    refine ⟨T₁ ⊓ T₂, K.intersection_covering hT₁ hT₂, fun V' f hf => ?_⟩
    have h : modRes P f (x + y) = modRes P f x + modRes P f y :=
      map_add (P.val.map f.op).hom x y
    rw [h]
    exact Pred_add _ _ (h₁ f hf.1) (h₂ f hf.2)
  have Loc_smul : ∀ {V : D} (c : (ringCatSheaf S).obj.obj (op V)) (x : P.val.obj (op V)),
      Loc V x → Loc V (c • x) := by
    rintro V c x ⟨T, hT, h⟩
    refine ⟨T, hT, fun V' f hf => ?_⟩
    obtain ⟨W, p, hp⟩ := h f hf
    have e : modRes P f (c • x) = ((ringCatSheaf S).obj.map f.op).hom c • modRes P f x :=
      P.val.map_smul f.op c x
    exact ⟨W, p, by rw [e]; exact Submodule.smul_mem _ _ hp⟩
  let T : ∀ X : Dᵒᵖ, Set (P.val.obj X) := fun X =>
    {y | ∃ (W : C) (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op X.unop))
      (m : N.val.obj (op W)), y = modulePullbackPointValue φ N p m}
  have hz : z ∈ (Stacks.SheafOfModules.localSpan P T).obj (op U) := by
    have eT : T = fun X : Dᵒᵖ => {y | ∃ (W : C) (p : (φ.geometric.L.obj
        ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op X.unop))
        (m : N.val.obj (op W)),
        y = evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj P)
          φ.geometric p ((modulePullbackUnitOnTypes φ N).hom.app (op W) m)} := by
      simp only [T, modulePullbackPointValue_eq]
      rfl
    rw [eT]
    exact modulePullback_mem_localSpan_unit φ N (op U) z
  have step : ∀ (V : D) (y : P.val.obj (op V)),
      y ∈ (Stacks.SheafOfModules.spanSubmodule P T).obj (op V) → Loc V y := by
    intro V y hy
    change y ∈ Submodule.span ((ringCatSheaf S).obj.obj (op V))
      {y : P.val.obj (op V) | ∃ (Z : Dᵒᵖ) (k : Z ⟶ op V) (t : P.val.obj Z),
        t ∈ T Z ∧ P.val.map k t = y} at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Z, k, t, ⟨W, p, m, rfl⟩, rfl⟩ := hy
      have hg : Pred Z.unop (modulePullbackPointValue φ N p m) := ⟨W, p, Submodule.subset_span ⟨m, rfl⟩⟩
      exact ⟨⊤, K.top_mem _, fun V' f _ => Pred_res f _ (Pred_res k.unop _ hg)⟩
    | zero => exact Loc_zero _
    | add x y _ _ hx hy => exact Loc_add _ _ hx hy
    | smul c x _ hx => exact Loc_smul _ _ hx
  have hcov := (Stacks.SheafOfModules.mem_localSpan_iff z).1 hz
  have h := fun ⦃V : D⦄ (f : V ⟶ U) (hf : Stacks.SheafOfModules.spanSieve P T z f) =>
    step V (modRes P f z) hf
  choose T' hT' h' using h
  refine ⟨Sieve.bind (Stacks.SheafOfModules.spanSieve P T z).arrows (fun V f hf => T' f hf),
    K.bind_covering hcov (fun V f hf => hT' f hf), ?_⟩
  rintro V' k ⟨V, k', f, hf, hk, rfl⟩
  rw [modRes_comp]
  exact h' f hf k' hk

/-- A combination of values at a point is locally a combination of the values of generators
of the source module. -/
private theorem exists_local_generator_span (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf R)) {W : C} {U : D}
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U))
    {I : Type w} (s : I → N.val.obj (op W))
    (gen : ∀ m : N.val.obj (op W), ∃ Sv ∈ J W, ∀ ⦃W' : C⦄ (h : W' ⟶ W), Sv h →
      modRes N h m ∈ Submodule.span ((ringCatSheaf R).obj.obj (op W'))
        (Set.range fun i => modRes N h (s i)))
    (z : ((modulePullback R S φ).obj N).val.obj (op U))
    (hz : z ∈ Submodule.span ((ringCatSheaf S).obj.obj (op U))
      (Set.range fun m : N.val.obj (op W) => modulePullbackPointValue φ N p m)) :
    ∃ T ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), T f →
      modRes ((modulePullback R S φ).obj N) f z ∈
        Submodule.span ((ringCatSheaf S).obj.obj (op U'))
          (Set.range fun i => modRes ((modulePullback R S φ).obj N) f (modulePullbackPointValue φ N p (s i))) := by
  classical
  let P := (modulePullback R S φ).obj N
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  choose Sm hSm hgen using gen
  let Sv : Sieve W := b.support.inf Sm
  have hSv : Sv ∈ J W :=
    Finset.inf_induction (p := fun T => T ∈ J W) (J.top_mem _)
      (fun x hx y hy => J.intersection_covering hx hy) (fun m _ => hSm m)
  obtain ⟨T, hT, hlift⟩ := inverseImage_point_locally_lifts φ.geometric Sv hSv p
  refine ⟨T, hT, fun U' f hf => ?_⟩
  obtain ⟨W', h, hh, p', hp'⟩ := hlift f hf
  have hmem : ∀ m ∈ b.support, modRes P f (modulePullbackPointValue φ N p m) ∈
      Submodule.span ((ringCatSheaf S).obj.obj (op U'))
        (Set.range fun i => modRes P f (modulePullbackPointValue φ N p (s i))) := by
    intro m hm
    have e : ∀ n : N.val.obj (op W), modulePullbackPointValue φ N p' (modRes N h n) =
        modRes P f (modulePullbackPointValue φ N p n) := fun n =>
      (modulePullbackPointValue_map φ N h p' n).trans
        ((congrArg (fun t => modulePullbackPointValue φ N t n) hp').trans (modulePullbackPointValue_restrict φ N f p n))
    have h1 := modulePullbackPointValue_mem_span φ N p' _ _ (hgen m h ((Finset.inf_le hm : Sv ≤ Sm m) _ hh))
    have e' : (fun i => modulePullbackPointValue φ N p' (modRes N h (s i))) =
        fun i => modRes P f (modulePullbackPointValue φ N p (s i)) := funext fun i => e (s i)
    rw [e', e] at h1
    exact h1
  have hsum : Finsupp.linearCombination ((ringCatSheaf S).obj.obj (op U))
      (fun m => modulePullbackPointValue φ N p m) b = z := hb
  rw [← hsum, modRes_linearCombination, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (hmem m ?_)
  exact Finsupp.support_mapRange hm

/-- A map from a module pullback is an isomorphism when, near every point of the
inverse image, there are sections which generate the source module and whose
mates generate the target, with no more relations than in the pullback. -/
@[blueprint "qc_pullback_mate_iso_of_local_presentations"]
theorem modulePullback_isIso_of_local_presentations [HasBinaryProducts C]
    (φ : RingedToposMorphism R S) (N : SheafOfModules.{w} (ringCatSheaf R))
    (N' : SheafOfModules.{w} (ringCatSheaf S)) (α : (modulePullback R S φ).obj N ⟶ N')
    (H : ∀ (U : D) (W : C)
      (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U)),
      ∃ T ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), T f →
        ∃ (W' : C) (v : W' ⟶ W)
          (p' : (φ.geometric.L.obj
            ((presheafToSheaf J (Type w)).obj (yoneda.obj W'))).obj.obj (op U')),
          (φ.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U') p' =
              (φ.geometric.L.obj
                ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map f.op p ∧
          ∃ (I : Type w) (s : I → N.val.obj (op W')),
            (∀ m : N.val.obj (op W'), ∃ Sv ∈ J W', ∀ ⦃W'' : C⦄ (h : W'' ⟶ W'), Sv h →
              (show N.val.obj (op W'') from N.val.map h.op m) ∈
                Submodule.span ((ringCatSheaf R).obj.obj (op W''))
                  (Set.range fun i => show N.val.obj (op W'') from N.val.map h.op (s i))) ∧
            (∀ m : N'.val.obj (op U'), ∃ Sk ∈ K U', ∀ ⦃U'' : D⦄ (h : U'' ⟶ U'), Sk h →
              (show N'.val.obj (op U'') from N'.val.map h.op m) ∈
                Submodule.span ((ringCatSheaf S).obj.obj (op U''))
                  (Set.range fun i => show N'.val.obj (op U'') from N'.val.map h.op
                    (evaluateDirectImageSection
                      (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
                        sheafCompose K (forget AddCommGrpCat.{w})).obj N')
                      φ.geometric p' ((modulePullbackMateOnTypes φ N N' α).hom.app (op W') (s i))))) ∧
            (∀ ⦃U'' : D⦄ (k : U'' ⟶ U') (c : I →₀ (ringCatSheaf S).obj.obj (op U'')),
              Finsupp.linearCombination ((ringCatSheaf S).obj.obj (op U''))
                (fun i => show N'.val.obj (op U'') from N'.val.map k.op
                  (evaluateDirectImageSection
                    (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
                      sheafCompose K (forget AddCommGrpCat.{w})).obj N')
                    φ.geometric p' ((modulePullbackMateOnTypes φ N N' α).hom.app (op W') (s i)))) c = 0 →
              ∃ Sk ∈ K U'', ∀ ⦃U₃ : D⦄ (h : U₃ ⟶ U''), Sk h →
                Finsupp.linearCombination ((ringCatSheaf S).obj.obj (op U₃))
                  (fun i => show ((modulePullback R S φ).obj N).val.obj (op U₃) from
                    ((modulePullback R S φ).obj N).val.map (h ≫ k).op
                      (modulePullbackPointValue φ N p' (s i)))
                  (Finsupp.mapRange ((ringCatSheaf S).obj.map h.op).hom (map_zero _) c) = 0)) :
    IsIso α := by
  classical
  let P := (modulePullback R S φ).obj N
  let a : ∀ U : D, P.val.obj (op U) →ₗ[(ringCatSheaf S).obj.obj (op U)] N'.val.obj (op U) :=
    fun U => (α.val.app (op U)).hom
  have a_res : ∀ {U U' : D} (f : U' ⟶ U) (z : P.val.obj (op U)),
      a U' (modRes P f z) = modRes N' f (a U z) := fun f z =>
    PresheafOfModules.naturality_apply α.val f.op z
  have a_zero : ∀ {U U' : D} (f : U' ⟶ U), modRes N' f 0 = 0 :=
    fun f => map_zero (N'.val.map f.op).hom
  have hau : ∀ {W : C} {U : D}
      (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U))
      (m : N.val.obj (op W)),
      a U (modulePullbackPointValue φ N p m) =
        (evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj N')
          φ.geometric p ((modulePullbackMateOnTypes φ N N' α).hom.app (op W) m) :
            N'.val.obj (op U)) := by
    intro W U p m
    rw [modulePullbackPointValue_eq]
    have h1 := modulePullbackMateOnTypes_section φ N N' α (op W) m
    exact ((congrArg (evaluateDirectImageSection φ.geometric p) h1).trans
      (evaluateDirectImageSection_map φ.geometric _ p _)).symm
  have inj : ∀ (U : D) (z : P.val.obj (op U)), a U z = 0 →
      ∃ T ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), T f → modRes P f z = 0 := by
    intro U z haz
    obtain ⟨T, hT, h⟩ := exists_local_pointUnit_span φ N U z
    have main : ∀ ⦃U' : D⦄ (f : U' ⟶ U), T f → ∃ T₁ ∈ K U', ∀ ⦃U'' : D⦄ (k : U'' ⟶ U'),
        T₁ k → modRes P k (modRes P f z) = 0 := by
      intro U₁ f₁ hf₁
      obtain ⟨W, p, hp⟩ := h f₁ hf₁
      have haz₁ : a U₁ (modRes P f₁ z) = 0 := by
        rw [a_res, haz]
        exact a_zero f₁
      generalize modRes P f₁ z = z₁ at hp haz₁ ⊢
      obtain ⟨T₂, hT₂, hH⟩ := H U₁ W p
      have main₂ : ∀ ⦃U₂ : D⦄ (f₂ : U₂ ⟶ U₁), T₂ f₂ → ∃ T₃ ∈ K U₂,
          ∀ ⦃U₃ : D⦄ (k : U₃ ⟶ U₂), T₃ k → modRes P k (modRes P f₂ z₁) = 0 := by
        intro U₂ f₂ hf₂
        obtain ⟨W', v, p', hp', I, s, gen_n, -, rel⟩ := hH f₂ hf₂
        have hz₂ : modRes P f₂ z₁ ∈ Submodule.span ((ringCatSheaf S).obj.obj (op U₂))
            (Set.range fun m : N.val.obj (op W') => modulePullbackPointValue φ N p' m) := by
          refine Submodule.span_le.2 ?_ (modRes_mem_span P f₂ _ z₁ hp)
          rintro _ ⟨m, rfl⟩
          refine Submodule.subset_span ⟨modRes N v m, ?_⟩
          exact (modulePullbackPointValue_map φ N v p' m).trans
            ((congrArg (fun t => modulePullbackPointValue φ N t m) hp').trans (modulePullbackPointValue_restrict φ N f₂ p m))
        have haz₂ : a U₂ (modRes P f₂ z₁) = 0 := by
          rw [a_res, haz₁]
          exact a_zero f₂
        generalize modRes P f₂ z₁ = z₂ at hz₂ haz₂ ⊢
        obtain ⟨T₃, hT₃, h3⟩ := exists_local_generator_span φ N p' s gen_n z₂ hz₂
        have main₃ : ∀ ⦃U₃ : D⦄ (f₃ : U₃ ⟶ U₂), T₃ f₃ → ∃ T₄ ∈ K U₃,
            ∀ ⦃U₄ : D⦄ (k : U₄ ⟶ U₃), T₄ k → modRes P k (modRes P f₃ z₂) = 0 := by
          intro U₃ f₃ hf₃
          obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h3 f₃ hf₃)
          have hc' : Finsupp.linearCombination ((ringCatSheaf S).obj.obj (op U₃))
              (fun i => modRes P f₃ (modulePullbackPointValue φ N p' (s i))) c = modRes P f₃ z₂ := hc
          have hrel : Finsupp.linearCombination ((ringCatSheaf S).obj.obj (op U₃))
              (fun i => modRes N' f₃
                (evaluateDirectImageSection
                  (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
                    sheafCompose K (forget AddCommGrpCat.{w})).obj N')
                  φ.geometric p' ((modulePullbackMateOnTypes φ N N' α).hom.app (op W') (s i)))) c =
              0 := by
            have h1 := congrArg (a U₃) hc'
            rw [Finsupp.apply_linearCombination] at h1
            have h2 : (a U₃ ∘ fun i => modRes P f₃ (modulePullbackPointValue φ N p' (s i))) =
                fun i => modRes N' f₃
                  (evaluateDirectImageSection
                    (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
                      sheafCompose K (forget AddCommGrpCat.{w})).obj N')
                    φ.geometric p'
                    ((modulePullbackMateOnTypes φ N N' α).hom.app (op W') (s i))) := by
              funext i
              exact (a_res f₃ _).trans (congrArg (modRes N' f₃) (hau p' (s i)))
            rw [h2, a_res, haz₂] at h1
            exact h1.trans (a_zero f₃)
          obtain ⟨T₄, hT₄, h4⟩ := rel f₃ c hrel
          refine ⟨T₄, hT₄, fun U₄ k hk => ?_⟩
          rw [← hc', modRes_linearCombination]
          have e : (fun i => modRes P k (modRes P f₃ (modulePullbackPointValue φ N p' (s i)))) =
              fun i => modRes P (k ≫ f₃) (modulePullbackPointValue φ N p' (s i)) :=
            funext fun i => (modRes_comp P f₃ k _).symm
          rw [e]
          exact h4 k hk
        choose T₄ hT₄ h₄ using main₃
        refine ⟨Sieve.bind T₃.arrows (fun U₃ f₃ hf₃ => T₄ f₃ hf₃),
          K.bind_covering hT₃ (fun U₃ f₃ hf₃ => hT₄ f₃ hf₃), ?_⟩
        rintro U₄ k ⟨U₃, k', f₃, hf₃, hk, rfl⟩
        rw [modRes_comp]
        exact h₄ f₃ hf₃ k' hk
      choose T₃ hT₃ h₃ using main₂
      refine ⟨Sieve.bind T₂.arrows (fun U₂ f₂ hf₂ => T₃ f₂ hf₂),
        K.bind_covering hT₂ (fun U₂ f₂ hf₂ => hT₃ f₂ hf₂), ?_⟩
      rintro U₃ k ⟨U₂, k', f₂, hf₂, hk, rfl⟩
      rw [modRes_comp]
      exact h₃ f₂ hf₂ k' hk
    choose T₁ hT₁ h₁ using main
    refine ⟨Sieve.bind T.arrows (fun U' f hf => T₁ f hf),
      K.bind_covering hT (fun U' f hf => hT₁ f hf), ?_⟩
    rintro U'' k ⟨U', k', f, hf, hk, rfl⟩
    rw [modRes_comp]
    exact h₁ f hf k' hk
  have surj : ∀ (U : D) (m : N'.val.obj (op U)),
      ∃ T ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), T f →
        ∃ z : P.val.obj (op U'), a U' z = modRes N' f m := by
    intro U m
    obtain ⟨T, hT, h⟩ := (ringedInverseImage_sections_locally_pulledBack φ.geometric R).1 U 0
    have main : ∀ ⦃U' : D⦄ (f : U' ⟶ U), T f → ∃ T₁ ∈ K U', ∀ ⦃U'' : D⦄ (k : U'' ⟶ U'),
        T₁ k → ∃ z : P.val.obj (op U''), a U'' z = modRes N' k (modRes N' f m) := by
      intro U₁ f₁ hf₁
      obtain ⟨W, p, -, -⟩ := h f₁ hf₁
      obtain ⟨T₂, hT₂, hH⟩ := H U₁ W p
      have main₂ : ∀ ⦃U₂ : D⦄ (f₂ : U₂ ⟶ U₁), T₂ f₂ → ∃ T₃ ∈ K U₂,
          ∀ ⦃U₃ : D⦄ (k : U₃ ⟶ U₂), T₃ k →
            ∃ z : P.val.obj (op U₃), a U₃ z = modRes N' k (modRes N' f₂ (modRes N' f₁ m)) := by
        intro U₂ f₂ hf₂
        obtain ⟨W', v, p', -, I, s, -, gen_k, -⟩ := hH f₂ hf₂
        obtain ⟨T₃, hT₃, h3⟩ := gen_k (modRes N' f₂ (modRes N' f₁ m))
        refine ⟨T₃, hT₃, fun U₃ k hk => ?_⟩
        have h4 : Submodule.span ((ringCatSheaf S).obj.obj (op U₃))
            (Set.range fun i => modRes N' k
              (evaluateDirectImageSection
                (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
                  sheafCompose K (forget AddCommGrpCat.{w})).obj N')
                φ.geometric p' ((modulePullbackMateOnTypes φ N N' α).hom.app (op W') (s i)))) ≤
            LinearMap.range (a U₃) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨i, rfl⟩
          exact ⟨modRes P k (modulePullbackPointValue φ N p' (s i)),
            (a_res k _).trans (congrArg (modRes N' k) (hau p' (s i)))⟩
        exact h4 (h3 k hk)
      choose T₃ hT₃ h₃ using main₂
      refine ⟨Sieve.bind T₂.arrows (fun U₂ f₂ hf₂ => T₃ f₂ hf₂),
        K.bind_covering hT₂ (fun U₂ f₂ hf₂ => hT₃ f₂ hf₂), ?_⟩
      rintro U₃ k ⟨U₂, k', f₂, hf₂, hk, rfl⟩
      rw [modRes_comp]
      exact h₃ f₂ hf₂ k' hk
    choose T₁ hT₁ h₁ using main
    refine ⟨Sieve.bind T.arrows (fun U' f hf => T₁ f hf),
      K.bind_covering hT (fun U' f hf => hT₁ f hf), ?_⟩
    rintro U'' k ⟨U', k', f, hf, hk, rfl⟩
    rw [modRes_comp]
    exact h₁ f hf k' hk
  let β := (SheafOfModules.toSheaf (ringCatSheaf S)).map α
  have : Sheaf.IsLocallyInjective β := by
    refine ⟨fun {X} x y hxy => ?_⟩
    obtain ⟨T, hT, h⟩ := inj X.unop
      ((show P.val.obj (op X.unop) from x) - (show P.val.obj (op X.unop) from y))
      (by rw [map_sub]; exact sub_eq_zero.2 hxy)
    refine K.superset_covering (fun U' f hf => ?_) hT
    have h1 := h f hf
    have h2 := map_sub (P.val.map f.op).hom (show P.val.obj (op X.unop) from x)
      (show P.val.obj (op X.unop) from y)
    exact sub_eq_zero.1 (h2.symm.trans h1)
  have : Sheaf.IsLocallySurjective β := by
    refine ⟨fun {U} t => ?_⟩
    obtain ⟨T, hT, h⟩ := surj U t
    refine K.superset_covering (fun U' f hf => ?_) hT
    exact h f hf
  have : IsIso β := (Sheaf.isLocallyBijective_iff_isIso β).1 ⟨inferInstance, inferInstance⟩
  exact isIso_of_reflects_iso α (SheafOfModules.toSheaf (ringCatSheaf S))

end HodgeAtoms.Stack
