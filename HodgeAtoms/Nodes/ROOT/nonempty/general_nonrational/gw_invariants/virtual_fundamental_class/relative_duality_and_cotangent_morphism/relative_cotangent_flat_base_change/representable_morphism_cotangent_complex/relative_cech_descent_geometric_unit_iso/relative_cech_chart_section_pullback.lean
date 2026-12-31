module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.augmentation_two_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.site_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.augmentation_two_cells.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.chart_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
import Mathlib.CategoryTheory.Sites.Sheafification

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Whether every lift of a chart `C` to an étale chart transports along a
morphism `h` of the underlying algebraic spaces to a lift of the chart `C'`
whose underlying map is `h` composed with the given lift's map. Transparent
abbreviation so that the predicate unfolds definitionally where used. -/
noncomputable abbrev relativeCechLiftExists {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {C C' : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    (h : C'.obj.left ⟶ C.obj.left) : Prop :=
  ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (p : relativeCechEtaleLift hS f hf a C W),
    ∃ p' : relativeCechEtaleLift hS f hf a C' W, p'.liftedMap = h ≫ p.liftedMap

/-- Inverting a transported comparison composite gives the canonical composite. -/
private theorem rcspbTrCell {B : Type*} [Bicategory B] {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    (fg : a ⟶ c) (v : c ⟶ d) {x : b ⟶ d} {y : a ⟶ d} (α : f ≫ x ≅ y) (β : x ≅ g ≫ v)
    (e : fg = f ≫ g) :
    (α.symm ≪≫ Bicategory.whiskerLeftIso f β ≪≫ (Bicategory.associator f g v).symm ≪≫
        Bicategory.whiskerRightIso (eqToIso e.symm) v).symm =
      Bicategory.whiskerRightIso (eqToIso e) v ≪≫ Bicategory.associator f g v ≪≫
        Bicategory.whiskerLeftIso f β.symm ≪≫ α := by
  subst e
  apply Iso.ext
  simp

/-- A comparison composite cancels against the composite it was built from. -/
private theorem rcspbBetaCell {B : Type*} [Bicategory B] {a b c : B} (s : a ⟶ b) (p : b ⟶ a)
    (sp : a ⟶ a) (v : a ⟶ c) {x : b ⟶ c} (β : x ≅ p ≫ v) (e : sp = s ≫ p) {z : a ⟶ c}
    (q : s ≫ x ≅ z) (u t : sp ≫ v ≅ z)
    (hq : q = Bicategory.whiskerLeftIso s β ≪≫ (Bicategory.associator s p v).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso e.symm) v ≪≫ t)
    (hu : u = t) :
    Bicategory.whiskerRightIso (eqToIso e) v ≪≫ Bicategory.associator s p v ≪≫
        Bicategory.whiskerLeftIso s β.symm ≪≫ q = u := by
  subst hq hu e
  apply Iso.ext
  simp

/-- Sections of a pulled-back sheaf of types on the relative Čech nerve pull back
along morphisms of the underlying algebraic spaces over `X`, given the
augmentation 2-cell as data: chart pullbacks along maps of chart spaces with a
specified isomorphism of augmentations, the corresponding transport of lifts,
and pullbacks to an étale chart along a map over `X` with its specified
comparison, with functoriality at the canonical composite, identity and
site-arrow 2-cells, and the evaluation compatibilities at lifts. -/
@[blueprint "relative_cech_chart_section_pullback"]
theorem relativeCechChartSectionPullback
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let ε := relativeCotangentAugmentation hS f hf a hX
    let L := ε.geometric.L
    let η := ε.geometric.adj.unit.app F
    ∃ (pb : ∀ {C C' : SimplicialSpaceEtaleSite D} (h : C'.obj.left ⟶ C.obj.left)
          (α : ofPresheafHom h.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
            relativeCechEtaleObjectAugmentation hS f hf a C'),
            (L.obj F).obj.obj (op C) → (L.obj F).obj.obj (op C'))
      (tr : ∀ {C C' : SimplicialSpaceEtaleSite D} (h : C'.obj.left ⟶ C.obj.left)
          (α : ofPresheafHom h.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
            relativeCechEtaleObjectAugmentation hS f hf a C')
          {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (p : relativeCechEtaleLift hS f hf a C W), relativeCechEtaleLift hS f hf a C' W)
      (sb : ∀ {C : SimplicialSpaceEtaleSite D}
          {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (σ : W.V ⟶ C.obj.left)
          (β : ofPresheafHom σ.hom ≫
            relativeCechEtaleObjectAugmentation hS f hf a C ≅ W.v),
          (L.obj F).obj.obj (op C) → F.obj.obj (op W)),
      (∀ {C C' : SimplicialSpaceEtaleSite D} (h : C'.obj.left ⟶ C.obj.left)
        (α : ofPresheafHom h.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
          relativeCechEtaleObjectAugmentation hS f hf a C')
        {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (p : relativeCechEtaleLift hS f hf a C W),
        (tr h α p).liftedMap = h ≫ p.liftedMap) ∧
      (∀ {C C' : SimplicialSpaceEtaleSite D} (h : C'.obj.left ⟶ C.obj.left)
        (α : ofPresheafHom h.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
          relativeCechEtaleObjectAugmentation hS f hf a C')
        {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (p : relativeCechEtaleLift hS f hf a C W)
        (x : F.obj.obj (op W)),
        pb h α (relativeCechChartEv hS f hf a hX F p (η.hom.app (op W) x)) =
          relativeCechChartEv hS f hf a hX F (tr h α p) (η.hom.app (op W) x)) ∧
      (∀ {C C' C'' : SimplicialSpaceEtaleSite D} (h : C'.obj.left ⟶ C.obj.left)
        (h' : C''.obj.left ⟶ C'.obj.left)
        (α : ofPresheafHom h.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
          relativeCechEtaleObjectAugmentation hS f hf a C')
        (α' : ofPresheafHom h'.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C' ≅
          relativeCechEtaleObjectAugmentation hS f hf a C'')
        (y : (L.obj F).obj.obj (op C)),
        pb (h' ≫ h) (rcspbAlphaComp hS f hf a h h' α α') y = pb h' α' (pb h α y)) ∧
      (∀ (C : SimplicialSpaceEtaleSite D)
        (y : (L.obj F).obj.obj (op C)), pb (𝟙 C.obj.left) (rcspbAlphaId hS f hf a C) y = y) ∧
      (∀ {C C' : SimplicialSpaceEtaleSite D} (d : C' ⟶ C)
        (y : (L.obj F).obj.obj (op C)),
        pb d.hom.left (rcspbAlphaSite hS f hf a d) y = (L.obj F).obj.map d.op y) ∧
      (∀ {C : SimplicialSpaceEtaleSite D}
        {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (σ : W.V ⟶ C.obj.left)
        (p : relativeCechEtaleLift hS f hf a C W) (hσ : σ ≫ p.liftedMap = 𝟙 W.V)
        (x : F.obj.obj (op W)),
        sb σ (rcspbBetaP hS f hf a p σ hσ)
          (relativeCechChartEv hS f hf a hX F p (η.hom.app (op W) x)) = x) ∧
      (∀ {C : SimplicialSpaceEtaleSite D}
        {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (p : relativeCechEtaleLift hS f hf a C W) (σ : W.V ⟶ C.obj.left)
        (β : ofPresheafHom σ.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅ W.v)
        (y : (L.obj F).obj.obj (op C)),
        pb (p.liftedMap ≫ σ) (rcspbAlphaFactor hS f hf a p σ β) y =
          relativeCechChartEv hS f hf a hX F p (η.hom.app (op W) (sb σ β y))) := by
  dsimp only
  obtain ⟨s, hbij, hunit, hsame⟩ := rcspbExistsChartSec hS f hf a hX F
  have hsite := rcspbSectionRestrict hS f hf a hX F s hbij hunit hsame
  choose inv hinv hinv' using fun C => Function.bijective_iff_has_inverse.1 (hbij C)
  refine ⟨fun {C C'} h α y => inv C' (rcspbPB hX h α F (s C y)),
    fun {C C'} h α {W} p =>
      ⟨h ≫ p.liftedMap, α.symm ≪≫ Bicategory.whiskerLeftIso _ p.comparison ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (eqToIso (ofPresheafHom_comp_algSpace h.hom p.liftedMap.hom).symm) _⟩,
    fun {C W} σ β y => (rcspbGermIdEquiv hX W F).symm (rcspbPB hX σ β F (s C y)),
    by intros; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C C' h α W p x
    refine (congrArg (inv C') ?_).trans (hinv C' _)
    rw [hunit C W p x, hunit C' W _ x]
    refine (rcspbPB_comp hX p.liftedMap h p.comparison.symm α F _).symm.trans ?_
    exact rcspbPB_heq hX rfl _ _ (heq_of_eq ((rcspbAlphaCompGen_eq hX _ _ _ _).trans
      (rcspbTrCell _ _ _ _ α p.comparison _).symm)) F _
  · intro C C' C'' h h' α α' y
    refine congrArg (inv C'') ?_
    rw [hinv' C']
    exact (rcspbPB_heq hX rfl _ _ (heq_of_eq ((rcspbAlphaComp_eq hS f hf a h h' α α').trans
      (rcspbAlphaCompGen_eq hX h h' α α').symm)) F _).trans (rcspbPB_comp hX h h' α α' F _)
  · intro C y
    refine (congrArg (inv C) ?_).trans (hinv C y)
    exact (rcspbPB_heq hX rfl _ _ (heq_of_eq ((rcspbAlphaId_eq hS f hf a C).trans
      (rcspbAlphaIdGen_eq hX).symm)) F _).trans (rcspbPB_id hX F _)
  · intro C C' d y
    exact (congrArg (inv C') (hsite C C' d y).symm).trans (hinv C' _)
  · intro C W σ p hσ x
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [hunit C W p x]
    refine (rcspbPB_comp hX p.liftedMap σ p.comparison.symm _ F _).symm.trans ?_
    refine (rcspbPB_congr hX hσ _ (rcspbAlphaIdGen hX) ?_ F _).trans (rcspbPB_id hX F _)
    refine (rcspbAlphaCompGen_eq hX _ _ _ _).trans ?_
    exact rcspbBetaCell _ _ _ _ p.comparison _ _ _ _ (rcspbBetaP_eq hS f hf a p σ hσ)
      (congrArg (fun z => eqToIso _ ≪≫ z) (rcspbAlphaIdGen_eq hX))
  · intro C W p σ β y
    refine (congrArg (inv C) ?_).trans (hinv C _)
    rw [hunit C W p]
    refine Eq.trans ?_ (congrArg (rcspbPB hX p.liftedMap p.comparison.symm F)
      (Equiv.apply_symm_apply (rcspbGermIdEquiv hX W F) _).symm)
    exact (rcspbPB_heq hX rfl _ _ (heq_of_eq ((rcspbAlphaFactor_eq hS f hf a p σ β).trans
      (rcspbAlphaCompGen_eq hX _ _ _ _).symm)) F _).trans
      (rcspbPB_comp hX σ p.liftedMap β p.comparison.symm F _)

end HodgeAtoms.Stack
