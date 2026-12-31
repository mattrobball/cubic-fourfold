module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.pair_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.pair_factor

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

/-- A section pair along a composite, from section pairs along the two maps. -/
theorem exists_spacePair_comp {A B E : AlgSpace.{u}} {f : A ⟶ B} {g : B ⟶ E} {k : A ⟶ E}
    (h : f ≫ g = k)
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace E).toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q₁ : SpacePair f V U) (q₂ : SpacePair g W V) :
    ∃ q : SpacePair k W U, q.1 = q₁.1 ≫ q₂.1 := by
  apply exists_spacePair k W U (q₁.1 ≫ q₂.1)
  have h₁ := spacePair_comm f q₁
  have h₂ := spacePair_comm g q₂
  have hk : f.hom ≫ g.hom = k.hom := congrArg (fun t => t.hom) h
  calc (q₁.1.hom ≫ q₂.1.hom) ≫ homOfStrongTrans W.v
      = q₁.1.hom ≫ q₂.1.hom ≫ homOfStrongTrans W.v := Category.assoc _ _ _
    _ = q₁.1.hom ≫ homOfStrongTrans V.v ≫ g.hom := congrArg (q₁.1.hom ≫ ·) h₂
    _ = (q₁.1.hom ≫ homOfStrongTrans V.v) ≫ g.hom := (Category.assoc _ _ _).symm
    _ = (homOfStrongTrans U.v ≫ f.hom) ≫ g.hom := congrArg (· ≫ g.hom) h₁
    _ = homOfStrongTrans U.v ≫ f.hom ≫ g.hom := Category.assoc _ _ _
    _ = homOfStrongTrans U.v ≫ k.hom := congrArg (homOfStrongTrans U.v ≫ ·) hk

/-- A section pair along a specified composite of two maps of spaces factors through a chart of
the middle space. -/
theorem exists_spacePair_factor_of_eq {A B E : AlgSpace.{u}} {f : A ⟶ B} {g : B ⟶ E} {k : A ⟶ E}
    (h : f ≫ g = k)
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace E).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor} (q : SpacePair k W U) :
    ∃ (V : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor)
      (q₁ : SpacePair f V U) (q₂ : SpacePair g W V), q₁.1 ≫ q₂.1 = q.1 := by
  subst h
  exact exists_spacePair_factor f g q

/-- Two successive pullbacks along section pairs are the pullback along any pair over the
composite with the composite map of charts. -/
theorem pairPull_comp_inv {A B E : AlgSpace.{u}} (f : A ⟶ B) {g : B ⟶ E} {k : A ⟶ E}
    (h : f ≫ g = k) (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing E)))
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace E).toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q₁ : SpacePair f V U) (q₂ : SpacePair g W V) (q : SpacePair k W U)
    (hq : q₁.1 ≫ q₂.1 = q.1) (y : ↥(N.val.obj (op W))) :
    ((spCongr h).hom.app N).val.app (op U) (((spCompIso f g).inv.app N).val.app (op U)
      (pairPull f ((spModPb g).obj N) q₁ (pairPull g N q₂ y))) = pairPull k N q y := by
  subst h
  have h₁ := pairPull_comp f g N q₁ q₂ q hq y
  have h₂ : ((spCompIso f g).inv.app N).val.app (op U)
      (pairPull f ((spModPb g).obj N) q₁ (pairPull g N q₂ y)) = pairPull (f ≫ g) N q y :=
    (congrArg (((spCompIso f g).inv.app N).val.app (op U)) h₁.symm).trans
      (ConcreteCategory.congr_hom (congrArg (fun t => t.val.app (op U))
        ((spCompIso f g).hom_inv_id_app N)) (pairPull (f ≫ g) N q y))
  exact (congrArg (((spCongr rfl).hom.app N).val.app (op U)) h₂).trans
    (pairPull_congr rfl N q q rfl y)

/-- Pullback of a chart section along a map of spaces, on a section pulled back along a pair. -/
theorem spPull_pairPull {A B E : AlgSpace.{u}} (f : A ⟶ B) {g : B ⟶ E} {k : A ⟶ E}
    (h : f ≫ g = k) (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing E)))
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace E).toSchPseudofunctor}
    (q₂ : SpacePair g W (identityChart B)) (q : SpacePair k W (identityChart A))
    (hq : (spSectionPair f).1 ≫ q₂.1 = q.1) (y : ↥(N.val.obj (op W))) :
    spPull N f h (pairPull g N q₂ y) = pairPull k N q y := by
  rw [spPull_eq, spSectionPullback_eq_etaleSectionPullback]
  exact (congrArg (fun z => ((spCongr h).hom.app N).val.app (op (identityChart A))
    (((spCompIso f g).inv.app N).val.app (op (identityChart A)) z))
      (pairPull_eq f ((spModPb g).obj N) (spSectionPair f) (pairPull g N q₂ y)).symm).trans
    (pairPull_comp_inv f h N (spSectionPair f) q₂ q hq y)

/-- A map of modules commutes with pullback of chart sections once it does so on the sections
pulled back along pairs. -/
theorem spPull_map_of_hom {A B : AlgSpace.{u}} (f : A ⟶ B) {E E' : AlgSpace.{u}} {g : B ⟶ E}
    {k : A ⟶ E} (h : f ≫ g = k) {g' : B ⟶ E'} {k' : A ⟶ E'} (h' : f ≫ g' = k')
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing E)))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (spRing E')))
    (t : (spModPb g).obj N ⟶ (spModPb g').obj M) (t' : (spModPb k).obj N ⟶ (spModPb k').obj M)
    (ht : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace E).toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
      (q : SpacePair k W U) (y : ↥(N.val.obj (op W))),
      ∃ (V : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject (ofAlgSpace E').toSchPseudofunctor)
        (q₁ : SpacePair f V U) (q₂ : SpacePair g W V) (q₂' : SpacePair g' W' V)
        (q' : SpacePair k' W' U) (y' : ↥(M.val.obj (op W'))),
        q₁.1 ≫ q₂.1 = q.1 ∧ q₁.1 ≫ q₂'.1 = q'.1 ∧
          t.val.app (op V) (pairPull g N q₂ y) = pairPull g' M q₂' y' ∧
          t'.val.app (op U) (pairPull k N q y) = pairPull k' M q' y')
    (z : chartSections ((spModPb g).obj N)) :
    t'.val.app (op (identityChart A)) (spPull N f h z) =
      spPull M f h' (t.val.app (op (identityChart B)) z) := by
  let a := (spCompIso f g).inv.app N ≫ (spCongr h).hom.app N
  let b := (spCompIso f g').inv.app M ≫ (spCongr h').hom.app M
  have key : a ≫ t' = (spModPb f).map t ≫ b := by
    rw [← cancel_epi ((spCompIso f g).hom.app N), ← cancel_epi ((spCongr h).inv.app N)]
    apply pairPull_hom_ext k N
    intro W U q y
    obtain ⟨V, W', q₁, q₂, q₂', q', y', hq, hq', hy, hy'⟩ := ht W U q y
    obtain ⟨q₀, hq₀⟩ := exists_spacePair_comp (rfl : f ≫ g = f ≫ g) q₁ q₂
    have e₁ : ((spCongr h).inv.app N).val.app (op U) (pairPull k N q y) =
        pairPull (f ≫ g) N q₀ y := by
      have h₁ := pairPull_congr h N q₀ q (hq₀.trans hq) y
      rw [← h₁]
      exact ConcreteCategory.congr_hom (congrArg (fun t => t.val.app (op U))
        ((spCongr h).hom_inv_id_app N)) (pairPull (f ≫ g) N q₀ y)
    have e₂ := pairPull_comp f g N q₁ q₂ q₀ hq₀.symm y
    have e₃ : ((spCompIso f g).hom.app N).val.app (op U)
        (((spCongr h).inv.app N).val.app (op U) (pairPull k N q y)) =
          pairPull f ((spModPb g).obj N) q₁ (pairPull g N q₂ y) :=
      (congrArg (((spCompIso f g).hom.app N).val.app (op U)) e₁).trans e₂
    have e₄ := pairPull_comp_inv f h N q₁ q₂ q hq y
    have e₅ := pairPull_comp_inv f h' M q₁ q₂' q' hq' y'
    have e₆ := (pairPull_naturality f t q₁ (pairPull g N q₂ y)).trans
      (congrArg (pairPull f ((spModPb g').obj M) q₁) hy)
    have l : t'.val.app (op U) (a.val.app (op U) (((spCompIso f g).hom.app N).val.app (op U)
        (((spCongr h).inv.app N).val.app (op U) (pairPull k N q y)))) = pairPull k' M q' y' :=
      (congrArg (fun z => t'.val.app (op U) (a.val.app (op U) z)) e₃).trans
        ((congrArg (t'.val.app (op U)) e₄).trans hy')
    have r : b.val.app (op U) (((spModPb f).map t).val.app (op U)
        (((spCompIso f g).hom.app N).val.app (op U)
          (((spCongr h).inv.app N).val.app (op U) (pairPull k N q y)))) = pairPull k' M q' y' :=
      (congrArg (fun z => b.val.app (op U) (((spModPb f).map t).val.app (op U) z)) e₃).trans
        ((congrArg (b.val.app (op U)) e₆).trans e₅)
    exact l.trans r.symm
  have hz := ConcreteCategory.congr_hom (congrArg (fun t => t.val.app (op (identityChart A))) key)
    (spSectionPullback f z)
  rw [spPull_eq, spPull_eq, spSectionPullback_naturality]
  exact hz

end HodgeAtoms.Stack
