module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback.transport_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningPushoutModuleCharts

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

/-- Section pairs along a map of algebraic spaces, from a chart of the source to a chart of the
target. -/
abbrev SpacePair {A B : Spaces.AlgSpace.{u}} (f : A ⟶ B)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor) : Type (u + 1) :=
  (sectionPairPresheaf (X := ofAlgSpace B) (X' := ofAlgSpace A)
    (Pseudofunctor.ofPresheafMap f.hom) W (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A)).obj (op U)

/-- The pullback of a section over a chart along a section pair. -/
noncomputable def pairPull {A B : Spaces.AlgSpace.{u}} (f : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q : SpacePair f W U) (y : ↥(N.val.obj (op W))) : ↥(((spModPb f).obj N).val.obj (op U)) :=
  @etaleSectionPullbackPub (ofAlgSpace B) (ofAlgSpace A) (Pseudofunctor.ofPresheafMap f.hom)
    (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A) N W U q y

theorem pairPull_eq {A B : Spaces.AlgSpace.{u}} (f : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q : SpacePair f W U) (y : ↥(N.val.obj (op W))) :
    pairPull f N q y = @etaleSectionPullbackPub (ofAlgSpace B) (ofAlgSpace A)
      (Pseudofunctor.ofPresheafMap f.hom) (algebraicSpace_isDeligneMumford B)
      (algebraicSpace_isDeligneMumford A) N W U q y := by
  rw [pairPull]

/-- Pullback along a section pair is natural in the module. -/
theorem pairPull_naturality {A B : Spaces.AlgSpace.{u}} (f : A ⟶ B)
    {N N' : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))} (β : N ⟶ N')
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q : SpacePair f W U) (y : ↥(N.val.obj (op W))) :
    ((spModPb f).map β).val.app (op U) (pairPull f N q y) =
      pairPull f N' q (β.val.app (op W) y) := by
  rw [pairPull_eq, pairPull_eq]
  exact (@etaleSectionPullbackPub_naturality_pub (ofAlgSpace B) (ofAlgSpace A)
    (Pseudofunctor.ofPresheafMap f.hom) (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A) N N' β W U q y).symm

private theorem pairPull_congr_pair {A B : Spaces.AlgSpace.{u}} (f : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    {q q' : SpacePair f W U} (h : q.1 = q'.1) (y : ↥(N.val.obj (op W))) :
    pairPull f N q y = pairPull f N q' y :=
  congrArg (fun p => pairPull f N p y)
    (spSectionPair_ext (Pseudofunctor.ofPresheafMap f.hom) W U h)

/-- Pullback along section pairs with equal maps of spaces, for equal maps of bases. -/
theorem pairPull_congr {A B : Spaces.AlgSpace.{u}} {f f' : A ⟶ B} (h : f = f')
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q : SpacePair f W U) (q' : SpacePair f' W U) (hq : q.1 = q'.1) (y : ↥(N.val.obj (op W))) :
    ((spCongr h).hom.app N).val.app (op U) (pairPull f N q y) = pairPull f' N q' y := by
  subst h
  rw [spCongr_eq, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply]
  exact pairPull_congr_pair f N hq y

/-- A section pair along a composite of stack maps, as a section pair along the composite map of
spaces. -/
private noncomputable def pairRebase {A B C : Spaces.AlgSpace.{u}} (f : A ⟶ B) (g : B ⟶ C)
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace C).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (s : (sectionPairPresheaf (X := ofAlgSpace C) (X' := ofAlgSpace A)
      ((Pseudofunctor.ofPresheafMap f.hom).vcomp (Pseudofunctor.ofPresheafMap g.hom)) W
      (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford A)).obj (op U)) :
    SpacePair (f ≫ g) W U :=
  ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v
    (Pseudofunctor.ofPresheafMapComp f.hom g.hom).symm⟩

private theorem pairRebase_two {A B C : Spaces.AlgSpace.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing C)))
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace C).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (s : (sectionPairPresheaf (X := ofAlgSpace C) (X' := ofAlgSpace A)
      ((Pseudofunctor.ofPresheafMap f.hom).vcomp (Pseudofunctor.ofPresheafMap g.hom)) W
      (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford A)).obj (op U))
    (y : ↥(N.val.obj (op W))) :
    ((Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford C)
          (algebraicSpace_isDeligneMumford A)
          (Pseudofunctor.ofPresheafMapComp f.hom g.hom))).hom.app N).val.app (op U)
      (@etaleSectionPullbackPub (ofAlgSpace C) (ofAlgSpace A)
        (Pseudofunctor.ofPresheafMap (f ≫ g).hom) (algebraicSpace_isDeligneMumford C)
        (algebraicSpace_isDeligneMumford A) N W U (pairRebase f g s) y) =
      @etaleSectionPullbackPub (ofAlgSpace C) (ofAlgSpace A)
        ((Pseudofunctor.ofPresheafMap f.hom).vcomp (Pseudofunctor.ofPresheafMap g.hom))
        (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford A) N W U s y :=
  @etaleSectionPullbackPub_twoIso_pub (ofAlgSpace C) (ofAlgSpace A)
    (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford A)
    (Pseudofunctor.ofPresheafMap (f ≫ g).hom)
    ((Pseudofunctor.ofPresheafMap f.hom).vcomp (Pseudofunctor.ofPresheafMap g.hom))
    (Pseudofunctor.ofPresheafMapComp f.hom g.hom) N W U s y

/-- The composite of two section pairs, as a section pair along the composite map. -/
private noncomputable def pairComp {A B C : Spaces.AlgSpace.{u}} (f : A ⟶ B) (g : B ⟶ C)
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace C).toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q₁ : SpacePair f V U) (q₂ : SpacePair g W V) : SpacePair (f ≫ g) W U :=
  pairRebase f g (etaleCompositeSectionPair (X := ofAlgSpace C) (Y := ofAlgSpace B)
    (Z := ofAlgSpace A) (Pseudofunctor.ofPresheafMap g.hom) (Pseudofunctor.ofPresheafMap f.hom)
    (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A) W V U q₂ q₁)

private theorem three_step {α β γ δ : Type*} (g₁ : α → β) (g₂ : β → γ) (g₃ : γ → δ)
    {a₁ a₂ : α} {b : β} {d : δ} (h1 : a₁ = a₂) (h2 : g₁ a₂ = b) (h3 : g₃ (g₂ b) = d) :
    g₃ (g₂ (g₁ a₁)) = d :=
  (congrArg (fun z => g₃ (g₂ (g₁ z))) h1).trans ((congrArg (fun z => g₃ (g₂ z)) h2).trans h3)

private theorem spCompIso_app_eq {A B C : Spaces.AlgSpace.{u}} (q : A ⟶ B) (r : B ⟶ C)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (spRing C)))
    (U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
    (z : ↥(((spModPb (q ≫ r)).obj M).val.obj (op U))) :
    ((spCompIso q r).hom.app M).val.app (op U) z =
      ((Sheaf.modulePullbackCompIso.{u + 1} (spRinged r) (spRinged q)).hom.app M).val.app (op U)
        (((Sheaf.modulePullbackTwoIso.{u + 1}
            (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
              (Pseudofunctor.ofPresheafMap r.hom) (Pseudofunctor.ofPresheafMap q.hom)
              (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
              (algebraicSpace_isDeligneMumford A))).hom.app M).val.app (op U)
          (((Sheaf.modulePullbackTwoIso.{u + 1}
              (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford C)
                (algebraicSpace_isDeligneMumford A)
                (Pseudofunctor.ofPresheafMapComp q.hom r.hom))).hom.app M).val.app (op U) z)) := by
  rw [spCompIso_eq]
  rfl

private theorem pairPull_comp_two {A B C : Spaces.AlgSpace.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing C)))
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace C).toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q₁ : SpacePair f V U) (q₂ : SpacePair g W V) (y : ↥(N.val.obj (op W))) :
    ((Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford C)
          (algebraicSpace_isDeligneMumford A)
          (Pseudofunctor.ofPresheafMapComp f.hom g.hom))).hom.app N).val.app (op U)
      (pairPull (f ≫ g) N (pairComp f g q₁ q₂) y) =
      @etaleSectionPullbackPub (ofAlgSpace C) (ofAlgSpace A)
        ((Pseudofunctor.ofPresheafMap f.hom).vcomp (Pseudofunctor.ofPresheafMap g.hom))
        (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford A) N W U
        (etaleCompositeSectionPair (X := ofAlgSpace C) (Y := ofAlgSpace B) (Z := ofAlgSpace A)
          (Pseudofunctor.ofPresheafMap g.hom) (Pseudofunctor.ofPresheafMap f.hom)
          (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
          (algebraicSpace_isDeligneMumford A) W V U q₂ q₁) y := by
  rw [pairPull_eq]
  exact pairRebase_two f g N _ y

private theorem pairPull_comp_three {A B C : Spaces.AlgSpace.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing C)))
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace C).toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q₁ : SpacePair f V U) (q₂ : SpacePair g W V) (y : ↥(N.val.obj (op W))) :
    ((Sheaf.modulePullbackCompIso.{u + 1} (spRinged g) (spRinged f)).hom.app N).val.app (op U)
      (((Sheaf.modulePullbackTwoIso.{u + 1}
          (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
            (Pseudofunctor.ofPresheafMap g.hom) (Pseudofunctor.ofPresheafMap f.hom)
            (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
            (algebraicSpace_isDeligneMumford A))).hom.app N).val.app (op U)
        (@etaleSectionPullbackPub (ofAlgSpace C) (ofAlgSpace A)
          ((Pseudofunctor.ofPresheafMap f.hom).vcomp (Pseudofunctor.ofPresheafMap g.hom))
          (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford A) N W U
          (etaleCompositeSectionPair (X := ofAlgSpace C) (Y := ofAlgSpace B) (Z := ofAlgSpace A)
            (Pseudofunctor.ofPresheafMap g.hom) (Pseudofunctor.ofPresheafMap f.hom)
            (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
            (algebraicSpace_isDeligneMumford A) W V U q₂ q₁) y)) =
      pairPull f ((spModPb g).obj N) q₁ (pairPull g N q₂ y) := by
  rw [pairPull_eq, pairPull_eq]
  exact @etaleSectionPullbackPub_comp_pub (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
    (Pseudofunctor.ofPresheafMap g.hom) (Pseudofunctor.ofPresheafMap f.hom)
    (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A) N W V U q₂ q₁ y

/-- Pullback along a composite section pair is the successive pullback. -/
theorem pairPull_comp {A B C : Spaces.AlgSpace.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing C)))
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace C).toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q₁ : SpacePair f V U) (q₂ : SpacePair g W V) (q : SpacePair (f ≫ g) W U)
    (h : q₁.1 ≫ q₂.1 = q.1) (y : ↥(N.val.obj (op W))) :
    ((spCompIso f g).hom.app N).val.app (op U) (pairPull (f ≫ g) N q y) =
      pairPull f ((spModPb g).obj N) q₁ (pairPull g N q₂ y) :=
  (spCompIso_app_eq f g N U _).trans (three_step
    (fun z => ((Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford C)
        (algebraicSpace_isDeligneMumford A)
        (Pseudofunctor.ofPresheafMapComp f.hom g.hom))).hom.app N).val.app (op U) z)
    (fun z => ((Sheaf.modulePullbackTwoIso.{u + 1}
      (@etaleRingedToposCompositionIso (ofAlgSpace C) (ofAlgSpace B) (ofAlgSpace A)
        (Pseudofunctor.ofPresheafMap g.hom) (Pseudofunctor.ofPresheafMap f.hom)
        (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
        (algebraicSpace_isDeligneMumford A))).hom.app N).val.app (op U) z)
    (fun z => ((Sheaf.modulePullbackCompIso.{u + 1} (spRinged g) (spRinged f)).hom.app N).val.app
      (op U) z)
    (pairPull_congr_pair (f ≫ g) N (q := q) (q' := pairComp f g q₁ q₂) h.symm y)
    (pairPull_comp_two f g N q₁ q₂ y) (pairPull_comp_three f g N q₁ q₂ y))

/-- The value, at a section pair, of a module map corresponding to a map out of the pullback. -/
private theorem unit_map_eval {X X' : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
    (c : (Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism φ hX hX')).obj M ⟶ P)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (s : (sectionPairPresheaf φ V hX hX').obj (op W)) (x : ↥(M.val.obj (op V))) :
    etaleEvalPub φ hX hX' (M := M) (P := P)
        ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism φ hX hX')).unit.app M ≫
          (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism φ hX hX')).map c) V W s x =
      c.val.app (op W) (etaleSectionPullbackPub φ hX hX' M V W s x) := by
  rw [etaleSectionPullback_apply]
  have h := etaleEvalPub_naturality_pub φ hX hX' (𝟙 M) c
    ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism φ hX hX')).unit.app M) _ (Category.id_comp _) V W s x
  rwa [Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply] at h

/-- Two maps into a module direct image are equal when all their values at section pairs agree. -/
private theorem directImage_hom_ext {X X' : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
    (a b : M ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism φ hX hX')).obj P)
    (h : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (s : (sectionPairPresheaf φ V hX hX').obj (op W)) (x : ↥(M.val.obj (op V))),
      etaleEvalPub φ hX hX' a V W s x = etaleEvalPub φ hX hX' b V W s x) : a = b := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have key : ∀ (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (s : (sectionPairPresheaf φ V.unop hX hX').obj (op W)), _ = _ := fun W s =>
    (etaleEvalPub_apply φ hX hX' a V.unop W s x).symm.trans
      ((h V.unop W s x).trans (etaleEvalPub_apply φ hX hX' b V.unop W s x))
  exact Sheaf.hom_ext (NatTrans.ext (funext fun W =>
    ConcreteCategory.hom_ext _ _ fun s => key W.unop s))

/-- Two maps out of a module pullback are equal when they agree on all pulled-back sections. -/
theorem etalePullback_hom_ext {X X' : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
    (b c : (Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism φ hX hX')).obj M ⟶ P)
    (h : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (s : (sectionPairPresheaf φ V hX hX').obj (op W)) (x : ↥(M.val.obj (op V))),
      b.val.app (op W) (etaleSectionPullbackPub φ hX hX' M V W s x) =
        c.val.app (op W) (etaleSectionPullbackPub φ hX hX' M V W s x)) : b = c := by
  apply ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing X'.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism φ hX hX')).homEquiv M P).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact directImage_hom_ext φ hX hX' M P _ _ fun V W s x =>
    (unit_map_eval φ hX hX' M P b V W s x).trans
      ((h V W s x).trans (unit_map_eval φ hX hX' M P c V W s x).symm)

/-- Two maps out of the pullback along a map of spaces are equal when they agree on all sections
pulled back along section pairs. -/
theorem pairPull_hom_ext {A B : Spaces.AlgSpace.{u}} (f : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    (P : SheafOfModules.{u + 1} (ringCatSheaf (spRing A))) (b c : (spModPb f).obj N ⟶ P)
    (h : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
      (q : SpacePair f W U) (y : ↥(N.val.obj (op W))),
      b.val.app (op U) (pairPull f N q y) = c.val.app (op U) (pairPull f N q y)) : b = c := by
  refine @etalePullback_hom_ext (ofAlgSpace B) (ofAlgSpace A) (Pseudofunctor.ofPresheafMap f.hom)
    (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A) N P b c ?_
  intro W U q y
  have h' := h W U q y
  rwa [pairPull_eq] at h'

end HodgeAtoms.Stack
