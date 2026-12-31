module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import Mathlib.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_simplicial_map_of_eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

/-!
# Evaluation of sections of direct images around a square

In a square of geometric morphisms filled by an isomorphism, evaluating a section along two
successive points on one side agrees with evaluating it along the matching points on the other
side, once the two transposes agree. This is applied to maps out of a module pullback.
-/

public noncomputable section

open CategoryTheory Limits Opposite HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The transposes of a map out of the two ways around a square of left adjoints. -/
private theorem transpose_square {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : B ⥤ D} {R₂ : D ⥤ B} {L₃ : A ⥤ C} {R₃ : C ⥤ A}
    {L₄ : C ⥤ D} {R₄ : D ⥤ C} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a₃ : L₃ ⊣ R₃) (a₄ : L₄ ⊣ R₄)
    (sq : L₁ ⋙ L₂ ≅ L₃ ⋙ L₄) {M : A} {N : C} (ψ : L₃.obj M ⟶ N) :
    a₁.unit.app M ≫ R₁.map (a₂.homEquiv _ _ (sq.hom.app M ≫ L₄.map ψ)) =
      (a₃.homEquiv _ _ ψ ≫ R₃.map (a₄.unit.app N)) ≫
        (conjugateIsoEquiv (a₃.comp a₄) (a₁.comp a₂) sq).hom.app (L₄.obj N) := by
  have h : ∀ k : (L₃ ⋙ L₄).obj M ⟶ L₄.obj N,
      (a₁.comp a₂).homEquiv M (L₄.obj N) (sq.hom.app M ≫ k) =
        (a₃.comp a₄).homEquiv M (L₄.obj N) k ≫
          (conjugateEquiv (a₃.comp a₄) (a₁.comp a₂) sq.hom).app (L₄.obj N) := by
    intro k
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
      (conjugateEquiv (a₃.comp a₄) (a₁.comp a₂) sq.hom).naturality k,
      ← Category.assoc ((a₃.comp a₄).unit.app M),
      unit_conjugateEquiv (a₃.comp a₄) (a₁.comp a₂) sq.hom M, Functor.map_comp, Category.assoc]
  have h₁ := h (L₄.map ψ)
  have h₂ : (a₃.comp a₄).homEquiv M (L₄.obj N) (L₄.map ψ) =
      a₃.homEquiv _ _ ψ ≫ R₃.map (a₄.unit.app N) := by
    rw [Adjunction.comp_homEquiv, ← a₃.homEquiv_naturality_right]
    refine congrArg (a₃.homEquiv _ _) ?_
    exact (a₄.homEquiv_unit _ _ _).trans (a₄.unit.naturality ψ).symm
  rw [h₂] at h₁
  refine Eq.trans ?_ h₁
  rw [Adjunction.comp_homEquiv]
  exact (a₁.homEquiv_unit _ _ _).symm

/-- The transpose of a map out of a composite of left adjoints, compared with the composite of the
transposes. -/
private theorem transpose_comp {A B D : Type*} [Category* A] [Category* B] [Category* D]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : B ⥤ D} {R₂ : D ⥤ B} {L : A ⥤ D} {R : D ⥤ A}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a : L ⊣ R) (t : L₁ ⋙ L₂ ≅ L) {M : A} {M' : B} {N : D}
    (θ : L₁.obj M ⟶ M') (θ' : L₂.obj M' ⟶ N) :
    a₁.homEquiv _ _ θ ≫ R₁.map (a₂.homEquiv _ _ θ') =
      a.homEquiv _ _ (t.inv.app M ≫ L₂.map θ ≫ θ') ≫
        (conjugateIsoEquiv a (a₁.comp a₂) t).hom.app N := by
  let k : L.obj M ⟶ N := t.inv.app M ≫ L₂.map θ ≫ θ'
  have h : (a₁.comp a₂).homEquiv M N (t.hom.app M ≫ k) =
      a.homEquiv M N k ≫ (conjugateEquiv a (a₁.comp a₂) t.hom).app N := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
      (conjugateEquiv a (a₁.comp a₂) t.hom).naturality k,
      ← Category.assoc (a.unit.app M),
      unit_conjugateEquiv a (a₁.comp a₂) t.hom M, Functor.map_comp, Category.assoc]
  have hk : t.hom.app M ≫ k = L₂.map θ ≫ θ' := by
    change t.hom.app M ≫ t.inv.app M ≫ L₂.map θ ≫ θ' = _
    rw [← Category.assoc, Iso.hom_inv_id_app]
    exact Category.id_comp _
  rw [hk] at h
  refine Eq.trans ?_ h
  rw [Adjunction.comp_homEquiv, ← a₁.homEquiv_naturality_right]
  exact congrArg (a₁.homEquiv _ _) (a₂.homEquiv_naturality_left θ θ').symm

variable {C D C' D' : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory C']
  [SmallCategory D'] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}

/-- Evaluating along a point `p` of a composite of geometric morphisms agrees with evaluating along
two successive points `σ` and `τ`, when the comparison `e` takes `p` to the pair. -/
theorem evaluateDirectImageSection_comp_iso (f : GeometricMorphism J K) (g : GeometricMorphism K K')
    (k : GeometricMorphism J K') (e : GeometricMorphism.Iso k (f.comp g)) {V : C} {U : D} {W : D'}
    (σ : (f.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (τ : (g.L.obj ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U))).obj.obj (op W))
    (p : (k.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
    (H : (e.alpha.hom.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op W) p =
      (g.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm σ))).hom.app (op W) τ)
    {F₀ : Sheaf J (Type (u + 1))} {F₁ : Sheaf K (Type (u + 1))} {F₃ : Sheaf K' (Type (u + 1))}
    (a : F₀ ⟶ f.R.obj F₁) (b : F₁ ⟶ g.R.obj F₃) (d : F₀ ⟶ k.R.obj F₃)
    (hd : a ≫ f.R.map b = d ≫ e.beta.hom.app F₃) (s : F₀.obj.obj (op V)) :
    evaluateDirectImageSection (F := F₃) k p (d.hom.app (op V) s) =
      evaluateDirectImageSection (F := F₃) g τ
        (b.hom.app (op U) (evaluateDirectImageSection (F := F₁) f σ (a.hom.app (op V) s))) := by
  have hβ : conjugateEquiv (f.comp g).adj k.adj e.alpha.hom = e.beta.inv := by
    rw [Sheaf.geometricIso_beta_eq_conjugate e]
    rfl
  let t : ((f.comp g).R.obj F₃).obj.obj (op V) := (a ≫ f.R.map b).hom.app (op V) s
  have h₁ : ((conjugateEquiv (f.comp g).adj k.adj e.alpha.hom).app F₃).hom.app (op V) t =
      d.hom.app (op V) s := by
    rw [hβ]
    have h : (a ≫ f.R.map b) ≫ e.beta.inv.app F₃ = d := by
      rw [hd, Category.assoc, Iso.hom_inv_id_app]
      exact Category.comp_id _
    exact congrArg (fun m : F₀ ⟶ k.R.obj F₃ => m.hom.app (op V) s) h
  refine (congrArg (evaluateDirectImageSection (F := F₃) k p) h₁).symm.trans ?_
  refine (evaluateDirectImageSection_conjugate e.alpha.hom p t).trans ?_
  refine (congrArg (fun z => evaluateDirectImageSection (F := F₃) (f.comp g) z t) H).trans ?_
  refine (evaluateDirectImageSection_comp f g σ τ t).trans ?_
  exact congrArg (evaluateDirectImageSection (F := F₃) g τ)
    (evaluateDirectImageSection_map f b σ (a.hom.app (op V) s))

/-- In a square of geometric morphisms, evaluating along `σ` and `τ` agrees with evaluating along
the matching points `σ'` and `τ'`, when the two maps into the iterated direct images agree through
the comparison of the square. -/
theorem evaluateDirectImageSection_square (f : GeometricMorphism J K) (g : GeometricMorphism K K')
    (h : GeometricMorphism J J') (f' : GeometricMorphism J' K')
    (e : GeometricMorphism.Iso (f.comp g) (h.comp f'))
    {V : C} {U : D} {U' : C'} {W : D'}
    (σ : (f.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (τ : (g.L.obj ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U))).obj.obj (op W))
    (σ' : (h.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U'))
    (τ' : (f'.L.obj ((presheafToSheaf J' (Type (u + 1))).obj (yoneda.obj U'))).obj.obj (op W))
    (H : (e.alpha.hom.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op W)
        ((g.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
          (yonedaEquiv.symm σ))).hom.app (op W) τ) =
      (f'.L.map (((sheafificationAdjunction J' (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm σ'))).hom.app (op W) τ')
    {F₀ : Sheaf J (Type (u + 1))} {F₁ : Sheaf K (Type (u + 1))} {F₂ : Sheaf J' (Type (u + 1))}
    {F₃ : Sheaf K' (Type (u + 1))} (a : F₀ ⟶ f.R.obj F₁) (b : F₁ ⟶ g.R.obj F₃)
    (a' : F₀ ⟶ h.R.obj F₂) (b' : F₂ ⟶ f'.R.obj F₃)
    (hsq : a ≫ f.R.map b = (a' ≫ h.R.map b') ≫ e.beta.inv.app F₃) (s : F₀.obj.obj (op V)) :
    evaluateDirectImageSection (F := F₃) g τ
        (b.hom.app (op U) (evaluateDirectImageSection (F := F₁) f σ (a.hom.app (op V) s))) =
      evaluateDirectImageSection (F := F₃) f' τ'
        (b'.hom.app (op U') (evaluateDirectImageSection (F := F₂) h σ' (a'.hom.app (op V) s))) := by
  have hβ : conjugateEquiv (h.comp f').adj (f.comp g).adj e.alpha.hom = e.beta.inv := by
    rw [Sheaf.geometricIso_beta_eq_conjugate e]
    rfl
  let t : ((h.comp f').R.obj F₃).obj.obj (op V) := (a' ≫ h.R.map b').hom.app (op V) s
  have h₁ := (evaluateDirectImageSection_map f b σ (a.hom.app (op V) s)).symm
  have h₂ := (evaluateDirectImageSection_map h b' σ' (a'.hom.app (op V) s)).symm
  have h₃ : (f.R.map b).hom.app (op V) (a.hom.app (op V) s) =
      ((conjugateEquiv (h.comp f').adj (f.comp g).adj e.alpha.hom).app F₃).hom.app (op V) t := by
    rw [hβ]
    exact congrArg (fun m : F₀ ⟶ f.R.obj (g.R.obj F₃) => m.hom.app (op V) s) hsq
  refine (congrArg (evaluateDirectImageSection (F := F₃) g τ) (h₁.trans
    (congrArg (evaluateDirectImageSection (F := g.R.obj F₃) f σ) h₃))).trans ?_
  refine Eq.trans ?_ (congrArg (evaluateDirectImageSection (F := F₃) f' τ') h₂).symm
  refine (evaluateDirectImageSection_comp f g σ τ _).symm.trans ?_
  refine Eq.trans ?_ (evaluateDirectImageSection_comp h f' σ' τ' t)
  refine (evaluateDirectImageSection_conjugate e.alpha.hom _ t).trans ?_
  exact congrArg (fun q => evaluateDirectImageSection (F := F₃) (h.comp f') q t) H

variable {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
  {R' : Sheaf J' CommRingCat.{u + 1}} {S' : Sheaf K' CommRingCat.{u + 1}}

/-- On underlying sheaves, the module direct image of a map is the direct image of the map. -/
private theorem toSheaf_map_directImage {X Y : Type (u + 1)} [SmallCategory X] [SmallCategory Y]
    {J₁ : GrothendieckTopology X} {J₂ : GrothendieckTopology Y}
    {A : Sheaf J₁ CommRingCat.{u + 1}} {B : Sheaf J₂ CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism A B) {M N : SheafOfModules.{u + 1} (ringCatSheaf B)}
    (x : M ⟶ N) :
    (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
        sheafCompose J₁ (forget AddCommGrpCat.{u + 1})).map ((Sheaf.moduleDirectImage φ).map x) =
      φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose J₂ (forget AddCommGrpCat.{u + 1})).map x) := by
  apply Sheaf.hom_ext
  ext U t
  exact Sheaf.moduleDirectImage_map_app φ _ U t

/-- Let `sq` compare the two ways around a square of module pullbacks and let its mate be, on
underlying sheaves, the comparison `e` of the square of geometric morphisms. Then the map induced by
`ψ` on the first way around, evaluated on a section pulled back along `σ` and `τ`, is the pullback
along the matching points of the value of `ψ`. -/
theorem modulePullback_evaluation_square
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S S')
    (h : Sheaf.RingedToposMorphism R R') (f' : Sheaf.RingedToposMorphism R' S')
    (e : GeometricMorphism.Iso (f.geometric.comp g.geometric) (h.geometric.comp f'.geometric))
    {Lf : SheafOfModules.{u + 1} (ringCatSheaf R) ⥤ SheafOfModules.{u + 1} (ringCatSheaf S)}
    {Lg : SheafOfModules.{u + 1} (ringCatSheaf S) ⥤ SheafOfModules.{u + 1} (ringCatSheaf S')}
    {Lh : SheafOfModules.{u + 1} (ringCatSheaf R) ⥤ SheafOfModules.{u + 1} (ringCatSheaf R')}
    {Lf' : SheafOfModules.{u + 1} (ringCatSheaf R') ⥤ SheafOfModules.{u + 1} (ringCatSheaf S')}
    (af : Lf ⊣ Sheaf.moduleDirectImage f) (ag : Lg ⊣ Sheaf.moduleDirectImage g)
    (ah : Lh ⊣ Sheaf.moduleDirectImage h) (af' : Lf' ⊣ Sheaf.moduleDirectImage f')
    (sq : Lf ⋙ Lg ≅ Lh ⋙ Lf') {M : SheafOfModules.{u + 1} (ringCatSheaf R)}
    {N : SheafOfModules.{u + 1} (ringCatSheaf R')} (ψ : Lh.obj M ⟶ N)
    (hsq : (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).map
          ((conjugateIsoEquiv (ah.comp af') (af.comp ag) sq).hom.app (Lf'.obj N)) =
      e.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf S') ⋙
        sheafCompose K' (forget AddCommGrpCat.{u + 1})).obj (Lf'.obj N)))
    {V : C} {U : D} {U' : C'} {W : D'}
    (σ : (f.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (τ : (g.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U))).obj.obj (op W))
    (σ' : (h.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U'))
    (τ' : (f'.geometric.L.obj
      ((presheafToSheaf J' (Type (u + 1))).obj (yoneda.obj U'))).obj.obj (op W))
    (H : (e.alpha.hom.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op W)
        ((g.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
          (yonedaEquiv.symm σ))).hom.app (op W) τ) =
      (f'.geometric.L.map (((sheafificationAdjunction J' (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm σ'))).hom.app (op W) τ')
    (m : M.val.obj (op V)) :
    evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S') ⋙
          sheafCompose K' (forget AddCommGrpCat.{u + 1})).obj (Lf'.obj N)) g.geometric τ
        ((ag.homEquiv _ _ (sq.hom.app M ≫ Lf'.map ψ)).val.app (op U)
          (evaluateDirectImageSection
            (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{u + 1})).obj (Lf.obj M)) f.geometric σ
            ((af.unit.app M).val.app (op V) m))) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S') ⋙
          sheafCompose K' (forget AddCommGrpCat.{u + 1})).obj (Lf'.obj N)) f'.geometric τ'
        ((af'.unit.app N).val.app (op U')
          (evaluateDirectImageSection
            (F := (SheafOfModules.toSheaf (ringCatSheaf R') ⋙
              sheafCompose J' (forget AddCommGrpCat.{u + 1})).obj N) h.geometric σ'
            ((ah.homEquiv _ _ ψ).val.app (op V) m))) := by
  let TR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
  let TS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})
  let TR' := SheafOfModules.toSheaf (ringCatSheaf R') ⋙
    sheafCompose J' (forget AddCommGrpCat.{u + 1})
  let TS' := SheafOfModules.toSheaf (ringCatSheaf S') ⋙
    sheafCompose K' (forget AddCommGrpCat.{u + 1})
  let a : TR.obj M ⟶ f.geometric.R.obj (TS.obj (Lf.obj M)) := TR.map (af.unit.app M)
  let b : TS.obj (Lf.obj M) ⟶ g.geometric.R.obj (TS'.obj (Lf'.obj N)) :=
    TS.map (ag.homEquiv _ _ (sq.hom.app M ≫ Lf'.map ψ))
  let a' : TR.obj M ⟶ h.geometric.R.obj (TR'.obj N) := TR.map (ah.homEquiv _ _ ψ)
  let b' : TR'.obj N ⟶ f'.geometric.R.obj (TS'.obj (Lf'.obj N)) := TR'.map (af'.unit.app N)
  have h₁ := congrArg (fun x => TR.map x) (transpose_square af ag ah af' sq ψ)
  have h₂ : a ≫ f.geometric.R.map b = (a' ≫ h.geometric.R.map b') ≫
      e.beta.inv.app (TS'.obj (Lf'.obj N)) := by
    have k₁ := toSheaf_map_directImage f (ag.homEquiv _ _ (sq.hom.app M ≫ Lf'.map ψ))
    have k₂ := toSheaf_map_directImage h (af'.unit.app N)
    refine Eq.trans ?_ (h₁.trans ?_)
    · exact ((TR.map_comp _ _).trans (congrArg (a ≫ ·) k₁)).symm
    · exact (TR.map_comp _ _).trans (congrArg₂ (· ≫ ·)
        ((TR.map_comp _ _).trans (congrArg (a' ≫ ·) k₂)) hsq)
  exact evaluateDirectImageSection_square f.geometric g.geometric h.geometric f'.geometric e
    σ τ σ' τ' H a b a' b' h₂ m

/-- Let `cmp` be a comparison between a composite of module pullbacks and the pullback along `k`
whose mate is, on underlying sheaves, the comparison `e` of geometric morphisms. Then the composite of
two maps out of module pullbacks, evaluated along a point of `k`, is evaluated along the two
successive points. -/
theorem modulePullback_evaluation_comp
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S S')
    (k : Sheaf.RingedToposMorphism R S')
    (e : GeometricMorphism.Iso k.geometric (f.geometric.comp g.geometric))
    {Lf : SheafOfModules.{u + 1} (ringCatSheaf R) ⥤ SheafOfModules.{u + 1} (ringCatSheaf S)}
    {Lg : SheafOfModules.{u + 1} (ringCatSheaf S) ⥤ SheafOfModules.{u + 1} (ringCatSheaf S')}
    {Lk : SheafOfModules.{u + 1} (ringCatSheaf R) ⥤ SheafOfModules.{u + 1} (ringCatSheaf S')}
    (af : Lf ⊣ Sheaf.moduleDirectImage f) (ag : Lg ⊣ Sheaf.moduleDirectImage g)
    (ak : Lk ⊣ Sheaf.moduleDirectImage k) (cmp : Lf ⋙ Lg ≅ Lk)
    {M : SheafOfModules.{u + 1} (ringCatSheaf R)} {M' : SheafOfModules.{u + 1} (ringCatSheaf S)}
    {N : SheafOfModules.{u + 1} (ringCatSheaf S')} (θ : Lf.obj M ⟶ M') (θ' : Lg.obj M' ⟶ N)
    (hcmp : (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).map
          ((conjugateIsoEquiv ak (af.comp ag) cmp).hom.app N) =
      e.beta.hom.app ((SheafOfModules.toSheaf (ringCatSheaf S') ⋙
        sheafCompose K' (forget AddCommGrpCat.{u + 1})).obj N))
    {V : C} {U : D} {W : D'}
    (σ : (f.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (τ : (g.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U))).obj.obj (op W))
    (p : (k.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
    (H : (e.alpha.hom.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op W) p =
      (g.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm σ))).hom.app (op W) τ)
    (m : M.val.obj (op V)) :
    evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S') ⋙
          sheafCompose K' (forget AddCommGrpCat.{u + 1})).obj N) k.geometric p
        ((ak.homEquiv _ _ (cmp.inv.app M ≫ Lg.map θ ≫ θ')).val.app (op V) m) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S') ⋙
          sheafCompose K' (forget AddCommGrpCat.{u + 1})).obj N) g.geometric τ
        ((ag.homEquiv _ _ θ').val.app (op U)
          (evaluateDirectImageSection
            (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M') f.geometric σ
            ((af.homEquiv _ _ θ).val.app (op V) m))) := by
  let TR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
  let TS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})
  let TS' := SheafOfModules.toSheaf (ringCatSheaf S') ⋙
    sheafCompose K' (forget AddCommGrpCat.{u + 1})
  let a : TR.obj M ⟶ f.geometric.R.obj (TS.obj M') := TR.map (af.homEquiv _ _ θ)
  let b : TS.obj M' ⟶ g.geometric.R.obj (TS'.obj N) := TS.map (ag.homEquiv _ _ θ')
  let d : TR.obj M ⟶ k.geometric.R.obj (TS'.obj N) :=
    TR.map (ak.homEquiv _ _ (cmp.inv.app M ≫ Lg.map θ ≫ θ'))
  have h₁ := congrArg (fun x => TR.map x) (transpose_comp af ag ak cmp θ θ')
  have h₂ : a ≫ f.geometric.R.map b = d ≫ e.beta.hom.app (TS'.obj N) := by
    refine Eq.trans ?_ (h₁.trans ?_)
    · exact ((TR.map_comp _ _).trans
        (congrArg (a ≫ ·) (toSheaf_map_directImage f (ag.homEquiv _ _ θ')))).symm
    · exact (TR.map_comp _ _).trans (congrArg (d ≫ ·) hcmp)
  exact evaluateDirectImageSection_comp_iso f.geometric g.geometric k.geometric e σ τ p H a b d h₂ m

end HodgeAtoms
