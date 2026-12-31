module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningPushoutModuleCharts
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

variable {X Y P Q : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
  (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q)

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

/-- The value of a comparison `A⁻¹ ≫ B` at the image under `A` of a section. -/
private theorem transport_apply {C : Type (u + 1)} [Category.{u + 1} C]
    {topo : GrothendieckTopology C} {R : Sheaf topo RingCat.{u + 1}}
    {P Q N : SheafOfModules.{u + 1} R} (A : P ≅ Q) (B : P ≅ N) (U : Cᵒᵖ)
    (w : ↥(P.val.obj U)) (y : ↥(Q.val.obj U)) (z : ↥(N.val.obj U))
    (hA : A.hom.val.app U w = y) (hB : B.hom.val.app U w = z) :
    (A.symm ≪≫ B).hom.val.app U y = z := by
  subst hA hB
  rw [Iso.trans_hom, Iso.symm_hom, Stacks.Root.SheafOfModules.comp_val_app_apply,
    ← Stacks.Root.SheafOfModules.comp_val_app_apply A.hom A.inv, A.hom_inv_id,
    Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply]

private theorem transport_chain {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ x₅ : C}
    (A' : x₀ ≅ x₁) (B' : x₀ ⟶ x₂) (c : x₁ ⟶ x₄) (μ : x₂ ⟶ x₅) (θ : x₀ ⟶ x₃) (A : x₃ ≅ x₄)
    (B : x₃ ⟶ x₅) (h1 : A'.hom ≫ c = θ ≫ A.hom) (h2 : B' ≫ μ = θ ≫ B) :
    (A'.inv ≫ B') ≫ μ = c ≫ A.inv ≫ B := by
  rw [Category.assoc, h2, Iso.inv_comp_eq, ← Category.assoc, h1, Category.assoc,
    A.hom_inv_id_assoc]

private theorem cell_condition_refl {B : Type*} [Bicategory B] {a b c : B} {t : a ⟶ b} {k : b ⟶ c}
    {x : a ⟶ c} (r : x ≅ t ≫ k) :
    Iso.refl x ≪≫ r = r ≪≫ Bicategory.whiskerLeftIso t (Iso.refl k) := by
  ext
  simp

/-- Cancelling the first two factors of a composite 2-cell. -/
theorem cell_condition_symm {C : Type*} [Category C] {x₁ x₂ x₃ x₄ x₅ : C}
    (m : x₁ ≅ x₂) (a : x₂ ≅ x₃) (w : x₃ ≅ x₄) (θ : x₅ ≅ x₄) :
    (m ≪≫ a ≪≫ w ≪≫ θ.symm).symm ≪≫ m ≪≫ a = θ ≪≫ w.symm := by
  ext
  simp

/-- A commuting square of modules, evaluated at a section. -/
theorem sections_square {C : Type (u + 1)} [Category.{u + 1} C]
    {topo : GrothendieckTopology C} {R : Sheaf topo RingCat.{u + 1}}
    {P Q Q' N : SheafOfModules.{u + 1} R} {a : P ⟶ Q} {b : Q ⟶ N} {a' : P ⟶ Q'} {b' : Q' ⟶ N}
    (h : a ≫ b = a' ≫ b') (U : Cᵒᵖ) (x : ↥(P.val.obj U)) :
    b.val.app U (a.val.app U x) = b'.val.app U (a'.val.app U x) := by
  rw [← Stacks.Root.SheafOfModules.comp_val_app_apply, h,
    Stacks.Root.SheafOfModules.comp_val_app_apply]

/-- The inverse of a comparison of module functors, evaluated at an image. -/
theorem inv_app_of_hom_app {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {topo : GrothendieckTopology C} {R : Sheaf topo RingCat.{u + 1}}
    {topo' : GrothendieckTopology D} {R' : Sheaf topo' RingCat.{u + 1}}
    {F G : SheafOfModules.{u + 1} R ⥤ SheafOfModules.{u + 1} R'} (e : F ≅ G)
    (N : SheafOfModules.{u + 1} R) (U : Dᵒᵖ) (w : ↥((F.obj N).val.obj U))
    (z : ↥((G.obj N).val.obj U)) (h : (e.hom.app N).val.app U w = z) :
    (e.inv.app N).val.app U z = w := by
  subst h
  rw [← Stacks.Root.SheafOfModules.comp_val_app_apply, Iso.hom_inv_id_app,
    Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply]

/-- For a 2-cell `l : g ≅ m ≫ w`, the pullback of a module along `g` is the pullback along `m`
of the pullback along `w`. -/
noncomputable def etaleCellIso
    (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {g : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (l : g ≅ Pseudofunctor.StrongTrans.vcomp m w)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (etalePullback hX hP g).obj M ≅ (etalePullback hY hP m).obj ((etalePullback hX hY w).obj M) :=
  (etalePullbackCell hX hY hP w m l).app M

theorem etaleCellIso_eq
    (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {g : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (l : g ≅ Pseudofunctor.StrongTrans.vcomp m w)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    etaleCellIso hX hY hP w m l M =
      (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hP l) ≪≫
        Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso w m hX hY hP) ≪≫
        Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism w hX hY)
          (inducedEtaleRingedToposMorphism m hY hP)).app M := by
  rw [etaleCellIso, etalePullbackCell_eq]

/-- Evaluation of the comparison on a pulled-back section. -/
theorem etaleCellIso_eval
    (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {g : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (l : g ≅ Pseudofunctor.StrongTrans.vcomp m w)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (T : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (s : (sectionPairPresheaf w V hX hY).obj (op U))
    (t : (sectionPairPresheaf m U hY hP).obj (op T)) (x : ↥(M.val.obj (op V))) :
    (etaleCellIso hX hY hP w m l M).hom.val.app (op T)
        (etaleSectionPullbackPub g hX hP M V T
          ⟨(etaleCompositeSectionPair w m hX hY hP V U T s t).1,
            (etaleCompositeSectionPair w m hX hY hP V U T s t).2 ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v l.symm⟩ x) =
      etaleSectionPullbackPub m hY hP ((etalePullback hX hY w).obj M) U T t
        (etaleSectionPullbackPub w hX hY M V U s x) := by
  rw [etaleCellIso]
  exact etalePullbackCell_eval hX hY hP w m l M V U T s t x

/-- For a square of stack maps commuting up to a 2-cell, the two iterated pullbacks agree. -/
noncomputable def etaleSquareIso
    (aug : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (v : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (w : Q.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (r : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (l : @Iso (P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      (Pseudofunctor.StrongTrans.vcomp v aug) (Pseudofunctor.StrongTrans.vcomp r w))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (etalePullback hY hP v).obj ((etalePullback hX hY aug).obj M) ≅
      (etalePullback hQ hP r).obj ((etalePullback hX hQ w).obj M) :=
  ((etalePullbackCell hX hY hP aug v (Iso.refl _)).app M).symm ≪≫
    (etalePullbackCell hX hQ hP w r l).app M

/-- The square comparison sends a section pulled back along one side to the section pulled
back along the other side, when the two pasted section pairs agree. -/
theorem etaleSquareIso_eval
    (aug : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (v : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (w : Q.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (r : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (l : @Iso (P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      (Pseudofunctor.StrongTrans.vcomp v aug) (Pseudofunctor.StrongTrans.vcomp r w))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (c' : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor)
    (T : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (s : (sectionPairPresheaf aug V hX hY).obj (op c))
    (t : (sectionPairPresheaf v c hY hP).obj (op T))
    (s' : (sectionPairPresheaf w V hX hQ).obj (op c'))
    (t' : (sectionPairPresheaf r c' hQ hP).obj (op T))
    (h : (⟨(etaleCompositeSectionPair aug v hX hY hP V c T s t).1,
        (etaleCompositeSectionPair aug v hX hY hP V c T s t).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v (Iso.refl _).symm⟩ :
        (sectionPairPresheaf (Pseudofunctor.StrongTrans.vcomp v aug) V hX hP).obj (op T)) =
      ⟨(etaleCompositeSectionPair w r hX hQ hP V c' T s' t').1,
        (etaleCompositeSectionPair w r hX hQ hP V c' T s' t').2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v l.symm⟩)
    (x : ↥(M.val.obj (op V))) :
    (etaleSquareIso hX hY hP hQ aug v w r l M).hom.val.app (op T)
        (etaleSectionPullbackPub v hY hP ((etalePullback hX hY aug).obj M) c T t
          (etaleSectionPullbackPub aug hX hY M V c s x)) =
      etaleSectionPullbackPub r hQ hP ((etalePullback hX hQ w).obj M) c' T t'
        (etaleSectionPullbackPub w hX hQ M V c' s' x) := by
  have h1 := etalePullbackCell_eval hX hY hP aug v (Iso.refl _) M V c T s t x
  have h2 := etalePullbackCell_eval hX hQ hP w r l M V c' T s' t' x
  rw [← h] at h2
  rw [etaleSquareIso]
  exact transport_apply ((etalePullbackCell hX hY hP aug v (Iso.refl _)).app M)
    ((etalePullbackCell hX hQ hP w r l).app M) (op T) _ _ _ h1 h2

/-- The square comparison is compatible with restriction along a map `d : P' ⟶ P`. -/
theorem etaleSquareIso_restrict {P' : StackInGroupoids.{u}} (hP' : IsDeligneMumford P')
    (aug : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (v : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (w : Q.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (r : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (l : @Iso (P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      (Pseudofunctor.StrongTrans.vcomp v aug) (Pseudofunctor.StrongTrans.vcomp r w))
    (d : P'.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    {v' : P'.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (δ : v' ≅ Pseudofunctor.StrongTrans.vcomp d v)
    {r' : P'.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    (ρ : r' ≅ Pseudofunctor.StrongTrans.vcomp d r)
    (l' : @Iso (P'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      (Pseudofunctor.StrongTrans.vcomp v' aug) (Pseudofunctor.StrongTrans.vcomp r' w))
    (h : l' ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ρ w ≪≫
        Pseudofunctor.StrongTrans.associator d r w =
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) δ aug ≪≫
        Pseudofunctor.StrongTrans.associator d v aug) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) d l)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (etaleSquareIso hX hY hP' hQ aug v' w r' l' M).hom ≫
        (etaleCellIso hQ hP hP' r d ρ ((etalePullback hX hQ w).obj M)).hom =
      (etaleCellIso hY hP hP' v d δ ((etalePullback hX hY aug).obj M)).hom ≫
        (etalePullback hP hP' d).map (etaleSquareIso hX hY hP hQ aug v w r l M).hom := by
  have p1 := etalePullbackCell_paste hX hY hP hP' aug v (Iso.refl _) d δ
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) δ aug ≪≫
      Pseudofunctor.StrongTrans.associator d v aug) (Iso.refl _)
    (cell_condition_refl (B := SchPseudofunctor.{u}) _) M
  have p2 := etalePullbackCell_paste hX hQ hP hP' w r l d ρ
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) δ aug ≪≫
      Pseudofunctor.StrongTrans.associator d v aug) l' h M
  rw [etaleSquareIso, etaleSquareIso, etaleCellIso, etaleCellIso, Iso.trans_hom, Iso.trans_hom,
    Functor.map_comp]
  exact transport_chain ((etalePullbackCell hX hY hP' aug v' (Iso.refl _)).app M) _ _ _ _
    ((etalePullback hP hP' d).mapIso
      ((etalePullbackCell hX hY hP aug v (Iso.refl _)).app M)) _ p1 p2

/-- The square comparison when the map `w` factors as `k` followed by `w'`. -/
theorem etaleSquareIso_post {Q' : StackInGroupoids.{u}} (hQ' : IsDeligneMumford Q')
    (aug : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (v : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (w : Q.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (r : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (l : @Iso (P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      (Pseudofunctor.StrongTrans.vcomp v aug) (Pseudofunctor.StrongTrans.vcomp r w))
    (w' : Q'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (k : Q.toSchPseudofunctor ⟶ Q'.toSchPseudofunctor)
    (κ : w ≅ Pseudofunctor.StrongTrans.vcomp k w')
    {r' : P.toSchPseudofunctor ⟶ Q'.toSchPseudofunctor}
    (ρ : r' ≅ Pseudofunctor.StrongTrans.vcomp r k)
    (l' : @Iso (P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      (Pseudofunctor.StrongTrans.vcomp v aug) (Pseudofunctor.StrongTrans.vcomp r' w'))
    (h : l' ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ρ w' ≪≫
        Pseudofunctor.StrongTrans.associator r k w' =
      l ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r κ)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (etaleSquareIso hX hY hP hQ' aug v w' r' l' M).hom ≫
        (etaleCellIso hQ' hQ hP k r ρ ((etalePullback hX hQ' w').obj M)).hom =
      (etaleSquareIso hX hY hP hQ aug v w r l M).hom ≫
        (etalePullback hQ hP r).map (etaleCellIso hX hQ' hQ w' k κ M).hom := by
  have p := etalePullbackCell_paste hX hQ' hQ hP w' k κ r ρ l l' h M
  rw [etaleSquareIso, etaleSquareIso, etaleCellIso, etaleCellIso, Iso.trans_hom, Iso.trans_hom,
    Category.assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) p

/-- The square comparison of a restricted section, along a map `d : P' ⟶ P`. -/
theorem etaleSquareIso_restrict_eval {P' : StackInGroupoids.{u}} (hP' : IsDeligneMumford P')
    (aug : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (v : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (w : Q.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (r : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (l : @Iso (P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      (Pseudofunctor.StrongTrans.vcomp v aug) (Pseudofunctor.StrongTrans.vcomp r w))
    (d : P'.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    {v' : P'.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (δ : v' ≅ Pseudofunctor.StrongTrans.vcomp d v)
    {r' : P'.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    (ρ : r' ≅ Pseudofunctor.StrongTrans.vcomp d r)
    (l' : @Iso (P'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      (Pseudofunctor.StrongTrans.vcomp v' aug) (Pseudofunctor.StrongTrans.vcomp r' w))
    (h : l' ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ρ w ≪≫
        Pseudofunctor.StrongTrans.associator d r w =
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) δ aug ≪≫
        Pseudofunctor.StrongTrans.associator d v aug) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) d l)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    {c c' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (e : c' ⟶ c)
    (T : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (T' : AlgebraicSpaceEtaleObject P'.toSchPseudofunctor)
    (a : (sectionPairPresheaf v c hY hP).obj (op T))
    (a' : (sectionPairPresheaf v' c' hY hP').obj (op T'))
    (b : (sectionPairPresheaf d T hP hP').obj (op T'))
    (hab : ((sectionPairFunctor v' hY hP').map e).hom.app (op T') a' =
      ⟨(etaleCompositeSectionPair v d hY hP hP' c T T' a b).1,
        (etaleCompositeSectionPair v d hY hP hP' c T T' a b).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T'.v δ.symm⟩)
    (y : ↥(((etalePullback hX hY aug).obj M).val.obj (op c))) :
    (etaleCellIso hQ hP hP' r d ρ ((etalePullback hX hQ w).obj M)).hom.val.app (op T')
        ((etaleSquareIso hX hY hP' hQ aug v' w r' l' M).hom.val.app (op T')
          (etaleSectionPullbackPub v' hY hP' ((etalePullback hX hY aug).obj M) c' T' a'
            (((etalePullback hX hY aug).obj M).val.map e.op y))) =
      etaleSectionPullbackPub d hP hP'
        ((etalePullback hQ hP r).obj ((etalePullback hX hQ w).obj M)) T T' b
        ((etaleSquareIso hX hY hP hQ aug v w r l M).hom.val.app (op T)
          (etaleSectionPullbackPub v hY hP ((etalePullback hX hY aug).obj M) c T a y)) := by
  refine (sections_square (etaleSquareIso_restrict hX hY hP hQ hP' aug v w r l d δ ρ l' h M)
    (op T') _).trans ?_
  refine Eq.trans ?_ (etaleSectionPullbackPub_naturality_pub d hP hP'
    (etaleSquareIso hX hY hP hQ aug v w r l M).hom T T' b
    (etaleSectionPullbackPub v hY hP ((etalePullback hX hY aug).obj M) c T a y)).symm
  refine congrArg (((etalePullback hP hP' d).map
    (etaleSquareIso hX hY hP hQ aug v w r l M).hom).val.app (op T')) ?_
  have he := etaleCellIso_eval hY hP hP' v d δ ((etalePullback hX hY aug).obj M) c T T' a b y
  rw [← hab] at he
  exact (congrArg _ (etaleSectionPullbackPub_map_chart v' hY hP'
    ((etalePullback hX hY aug).obj M) e T' a' y)).trans he

/-- The square comparison of a pulled-back section when the map `w` factors through `w'`. -/
theorem etaleSquareIso_post_eval {Q' : StackInGroupoids.{u}} (hQ' : IsDeligneMumford Q')
    (aug : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (v : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (w : Q.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (r : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (l : @Iso (P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      (Pseudofunctor.StrongTrans.vcomp v aug) (Pseudofunctor.StrongTrans.vcomp r w))
    (w' : Q'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (k : Q.toSchPseudofunctor ⟶ Q'.toSchPseudofunctor)
    (κ : w ≅ Pseudofunctor.StrongTrans.vcomp k w')
    {r' : P.toSchPseudofunctor ⟶ Q'.toSchPseudofunctor}
    (ρ : r' ≅ Pseudofunctor.StrongTrans.vcomp r k)
    (l' : @Iso (P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      (Pseudofunctor.StrongTrans.vcomp v aug) (Pseudofunctor.StrongTrans.vcomp r' w'))
    (h : l' ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ρ w' ≪≫
        Pseudofunctor.StrongTrans.associator r k w' =
      l ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r κ)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (c' : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor)
    (T : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (s : (sectionPairPresheaf aug V hX hY).obj (op c))
    (t : (sectionPairPresheaf v c hY hP).obj (op T))
    (s' : (sectionPairPresheaf w V hX hQ).obj (op c'))
    (t' : (sectionPairPresheaf r c' hQ hP).obj (op T))
    (hst : (⟨(etaleCompositeSectionPair aug v hX hY hP V c T s t).1,
        (etaleCompositeSectionPair aug v hX hY hP V c T s t).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v (Iso.refl _).symm⟩ :
        (sectionPairPresheaf (Pseudofunctor.StrongTrans.vcomp v aug) V hX hP).obj (op T)) =
      ⟨(etaleCompositeSectionPair w r hX hQ hP V c' T s' t').1,
        (etaleCompositeSectionPair w r hX hQ hP V c' T s' t').2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v l.symm⟩)
    (x : ↥(M.val.obj (op V))) :
    (etaleCellIso hQ' hQ hP k r ρ ((etalePullback hX hQ' w').obj M)).hom.val.app (op T)
        ((etaleSquareIso hX hY hP hQ' aug v w' r' l' M).hom.val.app (op T)
          (etaleSectionPullbackPub v hY hP ((etalePullback hX hY aug).obj M) c T t
            (etaleSectionPullbackPub aug hX hY M V c s x))) =
      etaleSectionPullbackPub r hQ hP
        ((etalePullback hQ' hQ k).obj ((etalePullback hX hQ' w').obj M)) c' T t'
        ((etaleCellIso hX hQ' hQ w' k κ M).hom.val.app (op c')
          (etaleSectionPullbackPub w hX hQ M V c' s' x)) := by
  refine (sections_square (etaleSquareIso_post hX hY hP hQ hQ' aug v w r l w' k κ ρ l' h M)
    (op T) _).trans ?_
  refine (congrArg (((etalePullback hQ hP r).map (etaleCellIso hX hQ' hQ w' k κ M).hom).val.app
    (op T)) (etaleSquareIso_eval hX hY hP hQ aug v w r l M V c c' T s t s' t' hst x)).trans ?_
  exact (etaleSectionPullbackPub_naturality_pub r hQ hP (etaleCellIso hX hQ' hQ w' k κ M).hom
    c' T t' (etaleSectionPullbackPub w hX hQ M V c' s' x)).symm

end HodgeAtoms.Stack
