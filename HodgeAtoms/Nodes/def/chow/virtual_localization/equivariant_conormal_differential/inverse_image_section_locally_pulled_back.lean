module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values

/-!
# Sections of an inverse image are locally pulled back
-/

public noncomputable section

open CategoryTheory Limits Opposite HodgeAtoms.Stack

namespace HodgeAtoms

universe w

set_option backward.isDefEq.respectTransparency false

/-- Evaluation of a section of a direct image commutes with restriction at the point. -/
private theorem eval_directImage_nat_arg {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) {W : C} {V₁ V₂ : D} {X' : Sheaf K (Type w)}
    (f : V₁ ⟶ V₂)
    (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V₂))
    (s : (g.R.obj X').obj.obj (op W)) :
    X'.obj.map f.op (evaluateDirectImageSection (F := X') g a s) =
      evaluateDirectImageSection (F := X') g
        ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map f.op a) s :=
  (evaluateDirectImageSection_point_map g X' f a s).symm

/-- Every section of an inverse image `g⁻¹ F` is, locally, the value at a point of the section of
`g_* g⁻¹ F` given by a section of `F`. -/
theorem inverseImage_section_locally_pulledBack {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) (F : Sheaf J (Type w))
    (V : D) (y : (g.L.obj F).obj.obj (op V)) :
    ({ arrows := fun V' v =>
         ∃ (W : C)
           (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V'))
           (s : F.obj.obj (op W)),
           (g.L.obj F).obj.map v.op y =
             evaluateDirectImageSection (F := g.L.obj F) g a
               ((g.adj.unit.app F).hom.app (op W) s)
       downward_closed := by
         intro V₁ V₂ f ⟨W, a, s, h⟩ g'
         refine ⟨W, (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map g'.op a, s, ?_⟩
         rw [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply, h,
           eval_directImage_nat_arg] } : Sieve V) ∈ K V := by
  let P : (V : D) → (g.L.obj F).obj.obj (op V) → Prop := fun V y =>
    ({ arrows := fun V' v =>
         ∃ (W : C)
           (a : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op V'))
           (s : F.obj.obj (op W)),
           (g.L.obj F).obj.map v.op y =
             evaluateDirectImageSection (F := g.L.obj F) g a
               ((g.adj.unit.app F).hom.app (op W) s)
       downward_closed := by
         intro V₁ V₂ f ⟨W, a, s, h⟩ g'
         refine ⟨W, (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map g'.op a, s, ?_⟩
         rw [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply, h,
           eval_directImage_nat_arg] } : Sieve V) ∈ K V
  have hP_map : ∀ {V₁ V₂ : D} (f : V₁ ⟶ V₂) (y : (g.L.obj F).obj.obj (op V₂)),
      P V₂ y → P V₁ ((g.L.obj F).obj.map f.op y) := by
    intro V₁ V₂ f y hy
    refine K.superset_covering ?_ (K.pullback_stable f hy)
    intro V₃ g' ⟨W, a, s, h⟩
    refine ⟨W, a, s, ?_⟩
    rw [← h, ← types_comp_apply ((g.L.obj F).obj.map f.op) ((g.L.obj F).obj.map g'.op),
      ← CategoryTheory.Functor.map_comp, ← op_comp]
  have hP_local : ∀ {V : D} (y : (g.L.obj F).obj.obj (op V)) (R : Sieve V),
      R ∈ K V → (∀ ⦃V' : D⦄ (f : V' ⟶ V), R f → P V' ((g.L.obj F).obj.map f.op y)) → P V y := by
    intro V y R hR hloc
    refine K.transitive hR _ ?_
    intro V' f hf
    refine K.superset_covering ?_ (hloc f hf)
    intro V'' g' ⟨W, a, s, h⟩
    refine ⟨W, a, s, ?_⟩
    rw [← h, ← types_comp_apply ((g.L.obj F).obj.map f.op) ((g.L.obj F).obj.map g'.op),
      ← CategoryTheory.Functor.map_comp, ← op_comp]
  let U_pre : Dᵒᵖ ⥤ Type w :=
    { obj := fun V => { y : (g.L.obj F).obj.obj V // P V.unop y }
      map := fun {V₂ V₁} f => TypeCat.ofHom fun y =>
        ⟨(g.L.obj F).obj.map f y.1, by
          induction V₂ with | op V₂ =>
          induction V₁ with | op V₁ =>
          exact hP_map f.unop y.1 y.2⟩
      map_id := fun V => by
        ext ⟨y, hy⟩
        exact congrArg (fun m => m y) ((g.L.obj F).obj.map_id V)
      map_comp := fun {V₃ V₂ V₁} f₁ f₂ => by
        ext ⟨y, hy⟩
        exact congrArg (fun m => m y) ((g.L.obj F).obj.map_comp f₁ f₂) }
  have hU_sheaf : Presheaf.IsSheaf K U_pre := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro V R hR x hx
    have hGL : Presieve.IsSheafFor (g.L.obj F).obj R.arrows :=
      (isSheaf_iff_isSheaf_of_type K (g.L.obj F).obj).mp (g.L.obj F).property R hR
    let x' : Presieve.FamilyOfElements (g.L.obj F).obj R.arrows := fun V' f hf => (x f hf).1
    have hx' : x'.Compatible := by
      intro V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomp
      exact congrArg Subtype.val (hx g₁ g₂ hf₁ hf₂ hcomp)
    obtain ⟨y, hy_amalg, hy_uniq⟩ := hGL x' hx'
    have hyP : P V y := by
      refine hP_local y R hR ?_
      intro V' f hf
      rw [hy_amalg f hf]
      exact (x f hf).2
    refine ⟨⟨y, hyP⟩, ?_, ?_⟩
    · intro V' f hf
      exact Subtype.ext (hy_amalg f hf)
    · intro ⟨y', hy'⟩ hy'_amalg
      exact Subtype.ext (hy_uniq y' (fun V' f hf => congrArg Subtype.val (hy'_amalg f hf)))
  let U : Sheaf K (Type w) := ⟨U_pre, hU_sheaf⟩
  let ιU : U ⟶ g.L.obj F :=
    ⟨{ app := fun V => TypeCat.ofHom fun y => y.1
       naturality := fun _ _ _ => rfl }⟩
  let m_of : ∀ (W : C) (s : F.obj.obj (op W)),
      g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W)) ⟶ U := fun W s =>
    let Y_W := (presheafToSheaf J (Type w)).obj (yoneda.obj W)
    let f_s : Y_W ⟶ F :=
      ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W) F).symm (yonedaEquiv.symm s)
    ⟨{ app := fun V' => match V' with
        | op V' => TypeCat.ofHom fun a =>
            ⟨(g.L.map f_s).hom.app (op V') a, by
              refine K.superset_covering ?_ (K.top_mem V')
              intro V'' v _
              refine ⟨W, (g.L.obj Y_W).obj.map v.op a, s, ?_⟩
              have hnat := congrArg (fun m => m a) ((g.L.map f_s).hom.naturality v.op)
              dsimp only [types_comp_apply] at hnat
              rw [← hnat]
              unfold evaluateDirectImageSection
              have h1 : yonedaEquiv.symm ((g.adj.unit.app F).hom.app (op W) s) =
                  yonedaEquiv.symm s ≫ (sheafToPresheaf J (Type w)).map (g.adj.unit.app F) :=
                (yonedaEquiv_symm_naturality_right _ _ _).symm
              erw [h1]
              rw [(sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm]
              have h2 : (g.adj.homEquiv Y_W (g.L.obj F)).symm (f_s ≫ g.adj.unit.app F) =
                  g.L.map f_s := by
                have h3 : (g.adj.homEquiv Y_W (g.L.obj F)) (g.L.map f_s) =
                    f_s ≫ g.adj.unit.app F := by
                  simp [Adjunction.homEquiv_unit]
                rw [← h3]
                exact (g.adj.homEquiv Y_W (g.L.obj F)).symm_apply_apply (g.L.map f_s)
              exact congrArg (fun m => m.hom.app (op V'') ((g.L.obj Y_W).obj.map v.op a)) h2.symm⟩
       naturality := fun {V₁ V₂} v => by
         induction V₁ with | op V₁ =>
         induction V₂ with | op V₂ =>
         ext a
         exact congrArg (fun m => m a) ((g.L.map f_s).hom.naturality v) }⟩
  let ηU_val : ∀ (W : C) (s : F.obj.obj (op W)), (g.R.obj U).obj.obj (op W) := fun W s =>
    yonedaEquiv
      (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W) (g.R.obj U))
        ((g.adj.homEquiv _ U) (m_of W s)))
  have hι_ηU : ∀ (W : C) (s : F.obj.obj (op W)),
      (g.R.map ιU).hom.app (op W) (ηU_val W s) = (g.adj.unit.app F).hom.app (op W) s := by
    intro W s
    dsimp only [ηU_val]
    let Y_W := (presheafToSheaf J (Type w)).obj (yoneda.obj W)
    let f_s : Y_W ⟶ F :=
      ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W) F).symm (yonedaEquiv.symm s)
    have hcomp : m_of W s ≫ ιU = g.L.map f_s := by
      ext V' a
      induction V' with | op V' => rfl
    have h3 : (g.adj.homEquiv Y_W (g.L.obj F)) (g.L.map f_s) = f_s ≫ g.adj.unit.app F := by
      simp [Adjunction.homEquiv_unit]
    have key : (sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W) (g.R.obj U)
          (g.adj.homEquiv Y_W U (m_of W s)) ≫ (g.R.map ιU).hom =
        yonedaEquiv.symm ((g.adj.unit.app F).hom.app (op W) s) := by
      refine ((sheafificationAdjunction J (Type w)).homEquiv_naturality_right _ _).symm.trans ?_
      refine (congrArg ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W)
        (g.R.obj (g.L.obj F))) ((g.adj.homEquiv_naturality_right _ _).symm.trans
          ((congrArg (g.adj.homEquiv Y_W (g.L.obj F)) hcomp).trans h3))).trans ?_
      refine ((sheafificationAdjunction J (Type w)).homEquiv_naturality_right _ _).trans ?_
      refine (congrArg (fun t => t ≫ (g.adj.unit.app F).hom)
        (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W) F).apply_symm_apply
          (yonedaEquiv.symm s))).trans ?_
      exact yonedaEquiv_symm_naturality_right _ _ _
    exact (yonedaEquiv_comp _ _).symm.trans
      ((congrArg yonedaEquiv key).trans (yonedaEquiv.apply_symm_apply _))
  have hRι_inj : ∀ {W : C} (t₁ t₂ : (g.R.obj U).obj.obj (op W)),
      (g.R.map ιU).hom.app (op W) t₁ = (g.R.map ιU).hom.app (op W) t₂ → t₁ = t₂ := by
    intro W t₁ t₂ h
    apply yonedaEquiv.symm.injective
    apply ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm.injective
    apply (g.adj.homEquiv _ _).symm.injective
    ext V' a
    induction V' with | op V' =>
    have h' := congrArg (fun t => evaluateDirectImageSection (F := g.L.obj F) g a t) h
    rw [evaluateDirectImageSection_map g ιU, evaluateDirectImageSection_map g ιU] at h'
    exact h'
  let ηU : F ⟶ g.R.obj U :=
    ⟨{ app := fun W => match W with
        | op W => TypeCat.ofHom fun s => ηU_val W s
       naturality := fun {W₁ W₂} f => by
         induction W₁ with | op W₁ =>
         induction W₂ with | op W₂ =>
         ext s
         apply hRι_inj
         have hnat := congrArg (fun m => m (ηU_val W₁ s)) ((g.R.map ιU).hom.naturality f)
         have hnat2 := congrArg (fun m => m s) ((g.adj.unit.app F).hom.naturality f)
         dsimp only [CategoryTheory.Functor.id_obj, types_comp_apply] at hnat hnat2
         change (g.R.map ιU).hom.app (op W₂) (ηU_val W₂ (F.obj.map f s)) =
           (g.R.map ιU).hom.app (op W₂) ((g.R.obj U).obj.map f (ηU_val W₁ s))
         rw [hι_ηU, hnat, hι_ηU]
         exact hnat2 }⟩
  have hηU_comp : ηU ≫ g.R.map ιU = g.adj.unit.app F := by
    ext W s
    induction W with | op W =>
    exact hι_ηU W s
  let r : g.L.obj F ⟶ U := (g.adj.homEquiv F U).symm ηU
  have hr_comp : r ≫ ιU = 𝟙 (g.L.obj F) := by
    dsimp only [r]
    rw [← g.adj.homEquiv_naturality_right_symm, hηU_comp]
    have h1 : (g.adj.homEquiv F (g.L.obj F)) (𝟙 (g.L.obj F)) = g.adj.unit.app F := by
      simp [Adjunction.homEquiv_unit]
    rw [← h1]
    exact (g.adj.homEquiv F (g.L.obj F)).symm_apply_apply (𝟙 (g.L.obj F))
  have heq : (r.hom.app (op V) y).1 = y :=
    congrArg (fun m => m.hom.app (op V) y) hr_comp
  rw [← heq]
  exact (r.hom.app (op V) y).2

end HodgeAtoms
