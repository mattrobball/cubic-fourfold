module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.naturality_eqToHom_conj

/-!
# Step of the identity modification: the modification itself

For fibre-compatible monoidal stack-morphism data from `[B/A]` to itself, there is a
modification from the strong transformation assigned to the identity chain map to the
identity strong transformation, whose components are, through the equalities identifying
the component functors with slice push-forwards, the identity isomorphisms `ι`.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- For fibre-compatible data `F` from `[B/A]` to itself, there is a modification from `η(id)` to
the identity strong transformation whose component at `U` is, through the equalities of
components, the unit isomorphism `ι` of `QuotientObject.pushforward_coherence` on the slice
site. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.identity_modification.modification"]
theorem QuotientObject.MonoidalStackMorphism.exists_identity_modification_modification
    {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
    (F : QuotientObject.MonoidalStackMorphism J A B A B d d
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))))
    (hF : QuotientObject.MonoidalStackMorphism.fiberCompatible d d F) :
      ∃ Γ : Pseudofunctor.StrongTrans.Modification (F.trans (𝟙 _) (𝟙 _) (by simp))
        (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)),
      ∀ U : C,
        let ι := @Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))
        let e := ι ((J.overPullback AddCommGrpCat U).map d)
        ∃ (hl : (F.trans (𝟙 _) (𝟙 _) (by simp)).app ⟨op U⟩ =
            (QuotientObject.pushforward (𝟙 (A.over U)) (𝟙 (B.over U)) (by simp)).toCatHom)
          (hr : (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).app ⟨op U⟩ =
            (𝟭 (sliceQuotientObjects J A B d U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm := by
  have hl : ∀ U : C, (F.trans (𝟙 A) (𝟙 B) (by simp)).app ⟨op U⟩ =
      (QuotientObject.pushforward (J := J.over U) (𝟙 (A.over U)) (𝟙 (B.over U))
        (by simp)).toCatHom := by
    intro U
    have h1 := hF.1 (𝟙 A) (𝟙 B) (by simp) U
    simpa only [CategoryTheory.Functor.map_id] using h1
  have hr : ∀ U : C,
      (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).app ⟨op U⟩ =
        (𝟭 (sliceQuotientObjects J A B d U)).toCatHom := fun U => rfl
  have key : ∀ {U V : C} (g : V ⟶ U),
      Bicategory.whiskerLeft ((abelianQuotientStack J A B d).map g.op.toLoc)
          (eqToHom (hl V) ≫
            (Cat.Hom.isoMk ((@Classical.choose _ _
              (QuotientObject.pushforward_coherence (J := J.over V)))
              ((J.overPullback AddCommGrpCat V).map d))).hom ≫
            eqToHom (hr V).symm) ≫
          ((Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).naturality
            g.op.toLoc).hom =
        ((F.trans (𝟙 A) (𝟙 B) (by simp)).naturality g.op.toLoc).hom ≫
          Bicategory.whiskerRight
            (eqToHom (hl U) ≫
              (Cat.Hom.isoMk ((@Classical.choose _ _
                (QuotientObject.pushforward_coherence (J := J.over U)))
                ((J.overPullback AddCommGrpCat U).map d))).hom ≫
              eqToHom (hr U).symm)
            ((abelianQuotientStack J A B d).map g.op.toLoc) := by
    intro U V g
    have sliceEq : (QuotientObject.restrictionPullbackComparison (𝟙 A) (𝟙 B) (by simp) g).hom ≫
        Functor.whiskerRight ((@Classical.choose _ _
          (QuotientObject.pushforward_coherence (J := J.over U)))
          ((J.overPullback AddCommGrpCat U).map d)).hom
          (QuotientObject.pullbackFunctor J A B d g) =
      (QuotientObject.pullbackFunctor J A B d g).whiskerLeft ((@Classical.choose _ _
          (QuotientObject.pushforward_coherence (J := J.over V)))
          ((J.overPullback AddCommGrpCat V).map d)).hom ≫
        ((CategoryTheory.Functor.rightUnitor (QuotientObject.pullbackFunctor J A B d g)) ≪≫
          (CategoryTheory.Functor.leftUnitor
            (QuotientObject.pullbackFunctor J A B d g)).symm).hom := by
        have hquotientComp {z z' z'' : sliceQuotientObjects J A B d V}
            (q : z ⟶ z') (r : z' ⟶ z'') :
            (QuotientIso.toIso (q ≫ r)).hom.hom =
              (QuotientIso.toIso q).hom.hom ≫ (QuotientIso.toIso r).hom.hom := by
          rfl
        have hpullMap {P Q : Sheaf J AddCommGrpCat.{w}} {e : P ⟶ Q}
            {z z' : sliceQuotientObjects J P Q e U} (q : z ⟶ z') :
            ((QuotientObject.pullbackFunctor J P Q e g).map q).toIso.hom.hom =
              (J.overMapPullback (Type w) g).map q.toIso.hom.hom := by
          rfl
        have hcomponentToMap (χ₀ : A ⟶ A) (χ₁ : B ⟶ B)
            (commχ : d ≫ χ₁ = χ₀ ≫ d) (z : sliceQuotientObjects J A B d U) :
            Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map
                ((J.overPullback AddCommGrpCat V).map χ₀))
                ((QuotientObject.pullbackFunctor J A B d g).obj z).torsor ≫
              (QuotientObject.restrictionComparisonComponent χ₀ χ₁ commχ g z).hom.toIso.hom.hom =
            (J.overMapPullback (Type w) g).map
              (Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                ((J.overPullback AddCommGrpCat U).map χ₀)) z.torsor) := by
          simpa only [Functor.comp_obj, QuotientObject.restrictionComparisonComponent,
            QuotientObject.carrierRestrictionComparison,
            QuotientObject.carrierRestrictionComparison_forward] using
              (Sheaf.Torsor.toMap_mapLift _ _ : _ = _)
        have hrestrictionApp (χ₀ : A ⟶ A) (χ₁ : B ⟶ B)
            (commχ : d ≫ χ₁ = χ₀ ≫ d) (z : sliceQuotientObjects J A B d U) :
            (QuotientObject.restrictionPullbackComparison χ₀ χ₁ commχ g).hom.app z =
              (QuotientObject.restrictionComparisonComponent χ₀ χ₁ commχ g z).hom := by
          rfl
        ext x
        apply QuotientIso.ext
        apply Iso.ext
        apply Sheaf.Torsor.map_hom_ext
        rw [show ((QuotientObject.restrictionPullbackComparison (𝟙 A) (𝟙 B) (by simp) g).hom ≫
              Functor.whiskerRight ((@Classical.choose _ _
                (QuotientObject.pushforward_coherence (J := J.over U)))
                ((J.overPullback AddCommGrpCat U).map d)).hom
                (QuotientObject.pullbackFunctor J A B d g)).app x =
            (QuotientObject.restrictionPullbackComparison (𝟙 A) (𝟙 B) (by simp) g).hom.app x ≫
              (Functor.whiskerRight ((@Classical.choose _ _
                (QuotientObject.pushforward_coherence (J := J.over U)))
                ((J.overPullback AddCommGrpCat U).map d)).hom
                (QuotientObject.pullbackFunctor J A B d g)).app x from NatTrans.comp_app _ _ _]
        simp only [NatTrans.comp_app]
        rw [hrestrictionApp (𝟙 A) (𝟙 B) (by simp) x]
        have hcompL := hquotientComp
          (q := (QuotientObject.restrictionComparisonComponent (𝟙 A) (𝟙 B) (by simp) g x).hom)
          (r := (Functor.whiskerRight ((@Classical.choose _ _
            (QuotientObject.pushforward_coherence (J := J.over U)))
            ((J.overPullback AddCommGrpCat U).map d)).hom
            (QuotientObject.pullbackFunctor J A B d g)).app x)
        rw [hcompL]
        have hcompR := hquotientComp
          (q := (Functor.whiskerLeft (QuotientObject.pullbackFunctor J A B d g)
            ((@Classical.choose _ _
              (QuotientObject.pushforward_coherence (J := J.over V)))
              ((J.overPullback AddCommGrpCat V).map d)).hom).app x)
          (r := ((CategoryTheory.Functor.rightUnitor
            (QuotientObject.pullbackFunctor J A B d g)) ≪≫
            (CategoryTheory.Functor.leftUnitor
              (QuotientObject.pullbackFunctor J A B d g)).symm).hom.app x)
        rw [hcompR]
        have hcompMap := hcomponentToMap (𝟙 A) (𝟙 B) (by simp) x
        have hinvCompU : ∀ y : sliceQuotientObjects J A B d U,
            (((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U)))
              ((J.overPullback AddCommGrpCat U).map d)).inv.app y).toIso.hom.hom
              ≫
            (((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U)))
              ((J.overPullback AddCommGrpCat U).map d)).hom.app y).toIso.hom.hom
            = 𝟙 (y.torsor.sheaf) := by
          intro y
          exact congrArg (fun (f : _ ⟶ _) => (QuotientIso.toIso f).hom.hom) (((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))) ((J.overPullback AddCommGrpCat U).map d)) |>.inv_hom_id_app y)
        have hinvCompV : ∀ y : sliceQuotientObjects J A B d V,
            (((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over V)))
              ((J.overPullback AddCommGrpCat V).map d)).inv.app y).toIso.hom.hom
              ≫
            (((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over V)))
              ((J.overPullback AddCommGrpCat V).map d)).hom.app y).toIso.hom.hom
            = 𝟙 (y.torsor.sheaf) := by
          intro y
          exact congrArg (fun (f : _ ⟶ _) => (QuotientIso.toIso f).hom.hom)
            (((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over V)))
              ((J.overPullback AddCommGrpCat V).map d)) |>.inv_hom_id_app y)
        have hinvMapU : ∀ y : sliceQuotientObjects J A B d U,
            (((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))) ((J.overPullback AddCommGrpCat U).map d)).inv.app y).toIso.hom.hom =
            y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (𝟙 (A.over U))) := by
          intro y
          ext W p
          exact (Classical.choose_spec (Classical.choose_spec
            (QuotientObject.pushforward_coherence (J := J.over U)))).2.2.2.2.1
            ((J.overPullback AddCommGrpCat U).map d) y W.unop p
        have hinvMapV : ∀ y : sliceQuotientObjects J A B d V,
            (((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over V))) ((J.overPullback AddCommGrpCat V).map d)).inv.app y).toIso.hom.hom =
            y.torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map (𝟙 (A.over V))) := by
          intro y
          ext W p
          exact (Classical.choose_spec (Classical.choose_spec
            (QuotientObject.pushforward_coherence (J := J.over V)))).2.2.2.2.1
            ((J.overPullback AddCommGrpCat V).map d) y W.unop p
        have hmapHomU : ∀ y : sliceQuotientObjects J A B d U,
            y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (𝟙 (A.over U))) ≫ ((((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))) ((J.overPullback AddCommGrpCat U).map d)).hom.app y).toIso.hom.hom) = 𝟙 (y.torsor.sheaf) := by
          intro y
          exact (congrArg (fun t => t ≫ ((((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))) ((J.overPullback AddCommGrpCat U).map d)).hom.app y).toIso.hom.hom)) (hinvMapU y).symm).trans (hinvCompU y)
        have hmapHomV : ∀ y : sliceQuotientObjects J A B d V,
            y.torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map (𝟙 (A.over V))) ≫ ((((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over V))) ((J.overPullback AddCommGrpCat V).map d)).hom.app y).toIso.hom.hom) = 𝟙 (y.torsor.sheaf) := by
          intro y
          exact (congrArg (fun t => t ≫ ((((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over V))) ((J.overPullback AddCommGrpCat V).map d)).hom.app y).toIso.hom.hom)) (hinvMapV y).symm).trans (hinvCompV y)
        have hwR : ((Functor.whiskerRight ((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))) ((J.overPullback AddCommGrpCat U).map d)).hom (QuotientObject.pullbackFunctor J A B d g)).app x).toIso.hom.hom = ((J.overMapPullback (Type w) g).map (((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))) ((J.overPullback AddCommGrpCat U).map d)).hom.app x).toIso.hom.hom) := hpullMap (((((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))) ((J.overPullback AddCommGrpCat U).map d)).hom).app x))
        have hua : (((CategoryTheory.Functor.rightUnitor (QuotientObject.pullbackFunctor J A B d g)) ≪≫ (CategoryTheory.Functor.leftUnitor (QuotientObject.pullbackFunctor J A B d g)).symm).hom.app x) = (𝟙 ((QuotientObject.pullbackFunctor J A B d g).obj x)) := by
          simp
        have hL : (Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map ((J.overPullback AddCommGrpCat V).map (𝟙 A))) ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor) ≫ ((QuotientObject.restrictionComparisonComponent (𝟙 A) (𝟙 B) (by simp) g x).hom.toIso.hom.hom ≫ ((Functor.whiskerRight ((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))) ((J.overPullback AddCommGrpCat U).map d)).hom (QuotientObject.pullbackFunctor J A B d g)).app x).toIso.hom.hom) = 𝟙 (((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.sheaf) := by
          have hL' := ((congrArg (· ≫ ((Functor.whiskerRight ((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))) ((J.overPullback AddCommGrpCat U).map d)).hom (QuotientObject.pullbackFunctor J A B d g)).app x).toIso.hom.hom) hcompMap).trans
            ((congrArg (((J.overMapPullback (Type w) g).map (Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ((J.overPullback AddCommGrpCat U).map (𝟙 A))) x.torsor)) ≫ ·) hwR).trans
              ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
                ((congrArg ((J.overMapPullback (Type w) g).map ·) (hmapHomU x)).trans
                  (CategoryTheory.Functor.map_id _ _)))))
          exact (Category.assoc _ _ _).symm.trans hL'
        have hR : (Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map ((J.overPullback AddCommGrpCat V).map (𝟙 A))) ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor) ≫ (((Functor.whiskerLeft (QuotientObject.pullbackFunctor J A B d g) ((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over V))) ((J.overPullback AddCommGrpCat V).map d)).hom).app x).toIso.hom.hom ≫ (((CategoryTheory.Functor.rightUnitor (QuotientObject.pullbackFunctor J A B d g)) ≪≫ (CategoryTheory.Functor.leftUnitor (QuotientObject.pullbackFunctor J A B d g)).symm).hom.app x).toIso.hom.hom) = 𝟙 (((QuotientObject.pullbackFunctor J A B d g).obj x).torsor.sheaf) := by
          have hwhiskL : ((Functor.whiskerLeft (QuotientObject.pullbackFunctor J A B d g)
              ((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over V)))
                ((J.overPullback AddCommGrpCat V).map d)).hom).app x).toIso.hom.hom =
            (((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over V)))
              ((J.overPullback AddCommGrpCat V).map d)).hom.app
              ((QuotientObject.pullbackFunctor J A B d g).obj x)).toIso.hom.hom := rfl
          have hR' := ((congrArg (fun k => ((Sheaf.Torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map ((J.overPullback AddCommGrpCat V).map (𝟙 A))) ((QuotientObject.pullbackFunctor J A B d g).obj x).torsor) ≫ k) ≫ (((CategoryTheory.Functor.rightUnitor (QuotientObject.pullbackFunctor J A B d g)) ≪≫ (CategoryTheory.Functor.leftUnitor (QuotientObject.pullbackFunctor J A B d g)).symm).hom.app x).toIso.hom.hom) hwhiskL).trans
            ((congrArg (· ≫ (((CategoryTheory.Functor.rightUnitor (QuotientObject.pullbackFunctor J A B d g)) ≪≫ (CategoryTheory.Functor.leftUnitor (QuotientObject.pullbackFunctor J A B d g)).symm).hom.app x).toIso.hom.hom) (hmapHomV _)).trans
              ((Category.id_comp _).trans
                (congrArg (fun q => q.toIso.hom.hom) hua))))
          exact (Category.assoc _ _ _).symm.trans hR'
        exact hL.trans hR.symm
    rw [F.trans_naturality (𝟙 A) (𝟙 B) (by simp) g]
    exact naturality_eqToHom_conj (XU := (abelianQuotientStack J A B d).obj ⟨op U⟩)
      (XV := (abelianQuotientStack J A B d).obj ⟨op V⟩)
      (YU := (abelianQuotientStack J A B d).obj ⟨op U⟩)
      (YV := (abelianQuotientStack J A B d).obj ⟨op V⟩)
      (QuotientObject.pullbackFunctor J A B d g) (QuotientObject.pullbackFunctor J A B d g)
      (F.trans_app (𝟙 A) (𝟙 B) (by simp) U) (hr U)
      (F.trans_app (𝟙 A) (𝟙 B) (by simp) V) (hr V)
      (QuotientObject.restrictionPullbackComparison (𝟙 A) (𝟙 B) (by simp) g)
      ((CategoryTheory.Functor.rightUnitor (QuotientObject.pullbackFunctor J A B d g)) ≪≫
        (CategoryTheory.Functor.leftUnitor
          (QuotientObject.pullbackFunctor J A B d g)).symm)
      ((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U)))
        ((J.overPullback AddCommGrpCat U).map d)).hom
      ((@Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over V)))
        ((J.overPullback AddCommGrpCat V).map d)).hom
      sliceEq
  refine ⟨{
    app := fun a =>
      eqToHom (hl a.as.unop) ≫
        (Cat.Hom.isoMk ((@Classical.choose _ _
          (QuotientObject.pushforward_coherence (J := J.over a.as.unop)))
          ((J.overPullback AddCommGrpCat a.as.unop).map d))).hom ≫
        eqToHom (hr a.as.unop).symm
    naturality := fun {a b} f => by
      exact key f.as.unop }, fun U => ?_⟩
  · exact ⟨hl U, hr U, rfl⟩

end HodgeAtoms.Stack
