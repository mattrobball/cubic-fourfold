module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.ideal_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation.api
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Torsor

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

open Scheme.Modules

variable {B Y : Scheme.{u}} (q : Y ⟶ B)

/-- If two lifts on one thickening of a chart differ by a derivation, then their composites with a map
from a second thickening of the same chart differ by the composite of the derivation with the map of
ideals. -/
theorem liftPerturbation_comp_of_ideal_map {A A' B' : Scheme.{u}} (k : A ⟶ A') (l : A ⟶ B')
    [Surjective l] (w : B' ⟶ A') (e : l ≫ w = k) (I : A'.IdealSheafData) (I' : B'.IdealSheafData)
    (δ : (Scheme.Modules.pullback w).obj I.sheaf ⟶ I'.sheaf)
    (hδ : ∀ (U : A'.Opens) (s : Γ(I.sheaf, U)),
      I'.sheafι.app (w ⁻¹ᵁ U) (δ.app _ (w.pullbackSections _ U s)) = w.app U (I.sheafι.app U s))
    (a : A ⟶ Y) (g t : A' ⟶ Y) (hg : k ≫ g = a)
    (θ : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback k).obj I.sheaf)
    (h : liftPerturbation q k I a g t θ) :
    liftPerturbation q l I' a (w ≫ g) (w ≫ t)
      (θ ≫ (pullbackCongr e.symm).hom.app I.sheaf ≫ (pullbackComp l w).inv.app I.sheaf ≫
        (Scheme.Modules.pullback l).map δ) := by
  refine liftPerturbation_intro q fun U W hU x => ?_
  intro Ω dx
  let R := g ⁻¹ᵁ U
  have hR : k ⁻¹ᵁ R ≤ a ⁻¹ᵁ U := preimage_preimage_le_of_comp_eq hg U
  have hlg : l ≫ w ≫ g = a := by rw [← Category.assoc, e, hg]
  have hW : W ≤ w ⁻¹ᵁ R := le_preimage_of_preimage_le_of_comp_eq hlg hU
  obtain ⟨eg, et, v, hv, hv'⟩ := liftPerturbation_apply q h U R hR x
  have hWt : W ≤ (w ≫ t) ⁻¹ᵁ U := hW.trans (w.preimage_mono et)
  have hOR : l ⁻¹ᵁ W ≤ k ⁻¹ᵁ R := by
    subst e
    exact l.preimage_mono hW
  let v' := δ.app W (w.pullbackSectionsLE I.sheaf R W hW v)
  refine ⟨hW, hWt, v', ?_, ?_⟩
  · have h1 : (w ≫ t).appLE U W hWt x = w.appLE R W hW (t.appLE U R et x) := by
      rw [← Scheme.Hom.appLE_comp_appLE w t U R W et hW]
      rfl
    have h2 : (w ≫ g).appLE U W hW x = w.appLE R W hW (g.appLE U R eg x) := by
      rw [← Scheme.Hom.appLE_comp_appLE w g U R W eg hW]
      rfl
    rw [h1, h2, hv, map_add]
    exact congrArg _ (sheafι_app_pullbackSectionsLE w I I' δ hδ R W hW v).symm
  · let M : Y.Modules := (HodgeAtoms.schemeDifferentialPair q).1
    let m : Γ(M, U) := (HodgeAtoms.schemeDifferentialPair q).2.d x
    have hdx : ∀ (O : A.Opens) (hO : O ≤ a ⁻¹ᵁ U), a.pullbackSectionsLE M U O hO m =
        ((Scheme.Modules.pullback a).obj M).val.map (homOfLE hO).op
          (((pullbackPushforwardAdjunction a).unit.app M).app U m) := fun O hO =>
      (a.pullbackSectionsLE_apply M U O hO m).trans
        (congrArg (((Scheme.Modules.pullback a).obj M).presheaf.map (homOfLE hO).op)
          (a.pullbackSections_apply M U m))
    have h3 : θ.app (k ⁻¹ᵁ R) (a.pullbackSectionsLE M U _ hR m) = k.pullbackSections I.sheaf R v :=
      (congrArg (θ.app (k ⁻¹ᵁ R)) (hdx _ hR)).trans
        (hv'.symm.trans (k.pullbackSections_apply I.sheaf R v).symm)
    have hθ : θ.app (l ⁻¹ᵁ W) dx = k.pullbackSectionsLE I.sheaf R _ hOR v :=
      (congrArg (θ.app (l ⁻¹ᵁ W)) (hdx _ hU)).symm.trans
        (app_pullbackSectionsLE_of_app_pullbackSections (a := a) (k := k) (M := M) θ U R hR m v h3
          _ hOR hU)
    let χ := (pullbackCongr e.symm).hom.app I.sheaf ≫ (pullbackComp l w).inv.app I.sheaf ≫
        (Scheme.Modules.pullback l).map δ
    change _ = χ.app (l ⁻¹ᵁ W) (θ.app (l ⁻¹ᵁ W) dx)
    refine Eq.trans ?_ (congrArg (χ.app (l ⁻¹ᵁ W)) hθ).symm
    refine Eq.trans ?_
      (pullback_regroup_app_pullbackSectionsLE e.symm I.sheaf δ R W hW _ hOR le_rfl v).symm
    rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_apply]

/-- Two translates of one lift by the same derivation into the ideal of a square-zero thickening are
equal. -/
theorem liftPerturbation_unique {T T' V V' : Scheme.{u}} (i : T ⟶ T') (p : V ⟶ T) (r : V' ⟶ T')
    (l : V ⟶ V') (h : l ≫ r = p ≫ i) (hl : IsSquareZeroThickening l) (hI : l.ker = i.ker.comap r)
    (a : V ⟶ Y) (g t t' : V' ⟶ Y) (hg : l ≫ g = a) (ht : l ≫ t = a) (ht' : l ≫ t' = a)
    (θ : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf))
    (hA : liftPerturbation q l (i.ker.comap r) a g t
      (θ ≫ (pullbackComp p i).hom.app i.ker.sheaf ≫ (pullbackCongr h.symm).hom.app i.ker.sheaf ≫
        (pullbackComp l r).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback l).map (i.ker.pullbackSheafHom r)))
    (hB : liftPerturbation q l (i.ker.comap r) a g t'
      (θ ≫ (pullbackComp p i).hom.app i.ker.sheaf ≫ (pullbackCongr h.symm).hom.app i.ker.sheaf ≫
        (pullbackComp l r).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback l).map (i.ker.pullbackSheafHom r))) :
    t = t' := by
  have key : 𝟙 V' ≫ t = t' := by
    refine liftTranslate_baseChange i q p r l h (𝟙 V) (𝟙 V') l
      (by rw [Category.id_comp, Category.comp_id]) p r (Category.id_comp p) (Category.id_comp r) h
      hl hI a a (Category.id_comp a) g t g t' hg ht hg ht' (Category.id_comp g) θ θ
      (pullback_id_conj_eq a p (HodgeAtoms.schemeDifferentialPair q).1 _ θ).symm ?_ ?_
    · simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
      exact hA
    · simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
      exact hB
  rwa [Category.id_comp] at key

/-- Change of ideal for translated lifts. Let `i' ≫ α = i` for two square-zero thickenings `i`, `i'`,
with a map `κ` from the pullback of the ideal of `i` to the ideal of `i'`, and let `w` be a map of
thickened charts over `α`. If `t` is the translate of `g` by `θ`, and `t'` is the translate of `w ≫ g`
by the composite of `θ` with the map induced by `κ`, then `w ≫ t = t'`. -/
theorem liftTranslate_changeIdeal {T T' T'' A A' B' : Scheme.{u}} (i : T ⟶ T') (i' : T ⟶ T'')
    (α : T'' ⟶ T') (ha : i' ≫ α = i)
    (κ : (Scheme.Modules.pullback α).obj i.ker.sheaf ⟶ i'.ker.sheaf)
    (hκ : κ ≫ i'.ker.sheafι = i.ker.pullbackSheafHom α ≫ (i.ker.comap α).sheafι)
    (p : A ⟶ T) (k : A ⟶ A') (r : A' ⟶ T') (h : k ≫ r = p ≫ i)
    (l : A ⟶ B') (r' : B' ⟶ T'') (h' : l ≫ r' = p ≫ i')
    (hl : IsSquareZeroThickening l) (hI : l.ker = i'.ker.comap r')
    (w : B' ⟶ A') (e : l ≫ w = k) (hr : w ≫ r = r' ≫ α) (hle : i.ker.comap α ≤ i'.ker)
    (a : A ⟶ Y) (g t : A' ⟶ Y) (t' : B' ⟶ Y) (hg : k ≫ g = a) (ht : k ≫ t = a) (ht' : l ≫ t' = a)
    (θ : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf))
    (hA : liftPerturbation q k (i.ker.comap r) a g t
      (θ ≫ (pullbackComp p i).hom.app i.ker.sheaf ≫ (pullbackCongr h.symm).hom.app i.ker.sheaf ≫
        (pullbackComp k r).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback k).map (i.ker.pullbackSheafHom r)))
    (hB : liftPerturbation q l (i'.ker.comap r') a (w ≫ g) t'
      ((θ ≫ (Scheme.Modules.pullback p).map ((pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
          (pullbackComp i' α).inv.app i.ker.sheaf ≫ (Scheme.Modules.pullback i').map κ)) ≫
        (pullbackComp p i').hom.app i'.ker.sheaf ≫ (pullbackCongr h'.symm).hom.app i'.ker.sheaf ≫
          (pullbackComp l r').inv.app i'.ker.sheaf ≫
            (Scheme.Modules.pullback l).map (i'.ker.pullbackSheafHom r'))) :
    w ≫ t = t' := by
  have : IsFirstOrderThickening l :=
    (isFirstOrderThickening_iff l).mpr
      ⟨hl.1, by rw [← pow_two, hl.2, Scheme.IdealSheafData.zero_eq_bot]⟩
  have hle' : (i.ker.comap r).comap w ≤ i'.ker.comap r' := by
    rw [← Scheme.IdealSheafData.comap_comp, hr, Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono r' hle
  obtain ⟨δ, hδ⟩ := exists_pullback_sheaf_hom_of_comap_le w (i.ker.comap r) (i'.ker.comap r') hle'
  have hpaste := idealComparison_change i i' α ha i.ker i'.ker κ
    (sheafι_app_pullbackSections_of_comp_sheafι α i.ker i'.ker κ hκ) p k r h l r' h' w e hr δ hδ
  have hA' := liftPerturbation_comp_of_ideal_map q k l w e (i.ker.comap r) (i'.ker.comap r') δ hδ
    a g t hg _ hA
  rw [Category.assoc, hpaste, ← Category.assoc] at hA'
  exact liftPerturbation_unique q i' p r' l h' hl hI a (w ≫ g) (w ≫ t) t'
    (by rw [← Category.assoc, e, hg]) (by rw [← Category.assoc, e, ht]) ht' _ hA' hB

end HodgeAtoms.Stack
