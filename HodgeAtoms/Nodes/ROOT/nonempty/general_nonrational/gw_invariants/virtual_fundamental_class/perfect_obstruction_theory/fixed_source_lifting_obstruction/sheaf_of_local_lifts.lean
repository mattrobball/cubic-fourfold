module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.PresheafOfLocalLifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.algebraic_space_etale_nilpotent_thickening_lift
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_scheme_family_local_lifting
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
import Mathlib.CategoryTheory.Sites.Continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.def.stack_layer.etale_atlas_hom_ext
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_site_cohomology.scheme_etale_comparison.scheme_etale_category_equivalence.essentially_surjective.etale_of_etale_on_etale_presentation.etale_surjective_precomposition_cancellation

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

universe u

/-- The local-lift presheaf in the fixed-source nilpotent thickening setup is a sheaf. -/
@[blueprint "sheaf_of_local_lifts_presheaf_is_sheaf"]
private theorem sheaf_of_local_lifts_presheaf_is_sheaf
    {B : AlgSpace.{u}} {C₀ C : Over B} {Y : Scheme.{u}}
    (p : AlgSpace.ofScheme.obj Y ⟶ B) (f : C₀ ⟶ Over.mk p) (j : C₀ ⟶ C)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.left.hom) :
    let invariance := Stack.exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj
    let lift := Classical.choose invariance
    let v := Classical.choose (Classical.choose_spec invariance)
    let v' := Classical.choose (Classical.choose_spec (Classical.choose_spec invariance))
    let comparisons := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec invariance))
    let comparison := Classical.choose comparisons
    let squares := (Classical.choose_spec comparisons).2.2.1
    let overV := Over.lift _ (v ≫ (Functor.const _).map C₀.hom)
    let overV' := Over.lift _ (v' ≫ (Functor.const _).map C.hom)
    let vOver : overV ⟶ (Functor.const _).obj C₀ :=
      { app U := Over.homMk (v.app U) rfl
        naturality _ _ i := Over.OverMorphism.ext (v.naturality i) }
    let vOver' : overV' ⟶ (Functor.const _).obj C :=
      { app U := Over.homMk (v'.app U) rfl
        naturality _ _ i := Over.OverMorphism.ext (v'.naturality i) }
    let comparisonOver : overV ⟶ lift.functor ⋙ overV' :=
      { app U := Over.homMk (comparison.app U) (by
          change comparison.app U ≫ (v'.app (lift.functor.obj U) ≫ C.hom) =
            v.app U ≫ C₀.hom
          rw [← Category.assoc, (squares U).w, Category.assoc, j.w])
        naturality _ _ i := Over.OverMorphism.ext (comparison.naturality i) }
    let localLifts := presheafOfLocalLifts (vOver ≫ (Functor.const _).map f) comparisonOver
    Presieve.IsSheaf (Stack.schemeObjectSite (Stack.ofAlgSpace C₀.left).toSchPseudofunctor)
      localLifts := by
  intro invariance lift v v' comparisons comparison squares overV overV' vOver vOver'
    comparisonOver localLifts
  -- Maps from chart underlying spaces to a fixed algebraic space form a sheaf.
  have homSheaf : ∀ (X T : AlgSpace.{u}),
      Presieve.IsSheaf (Stack.schemeObjectSite (Stack.ofAlgSpace X).toSchPseudofunctor)
        { obj := fun A => A.unop.object.V ⟶ T
          map := fun i => ↾fun g => Stack.EtaleSiteHom.φ i.unop.hom ≫ g
          map_id := by
            intro A
            refine ConcreteCategory.hom_ext _ _ fun g => ?_
            exact Category.id_comp g
          map_comp := by
            intro A B C i k
            refine ConcreteCategory.hom_ext _ _ fun g => ?_
            show (Stack.EtaleSiteHom.φ k.unop.hom ≫ Stack.EtaleSiteHom.φ i.unop.hom) ≫ g =
              Stack.EtaleSiteHom.φ k.unop.hom ≫ (Stack.EtaleSiteHom.φ i.unop.hom ≫ g)
            exact Category.assoc _ _ _ } := by
    intro X T
    rw [Stack.schemeObjectSite, Precoverage.isSheaf_toGrothendieck_iff]
    generalize (Stack.ofAlgSpace X).toSchPseudofunctor = S
    intro A B f R hR
    rw [Precoverage.mem_comap_iff] at hR
    intro x hx
    let I := InducedCategory (Stack.AlgebraicSpaceEtaleObject S)
      (fun A : Stack.SchemeChartEtaleObjectData S => A.object)
    let ob : I → Stack.AlgebraicSpaceEtaleObject S :=
      fun A => Stack.SchemeChartEtaleObjectData.object A
    let mkC : ∀ (P : Stack.AlgebraicSpaceEtaleObject S) (U : AlgebraicGeometry.Scheme.{u}),
        (P.V.obj ≅ yoneda.obj U) → I :=
      fun P U e => (⟨P, U, ObjectProperty.isoMk _ e⟩ : Stack.SchemeChartEtaleObjectData S)
    let ι := Σ C : I, {h : C ⟶ B // (Sieve.pullback f (Sieve.generate R)).arrows h}
    have hcov : ∀ (Tst : AlgebraicGeometry.Scheme.{u}) (b : (ob B).V.obj.obj (Opposite.op Tst)),
        (⨆ p : ι, Presheaf.imageSieve (Stack.EtaleSiteHom.φ p.2.1.hom).hom b) ∈
          AlgebraicGeometry.Scheme.fppfTopology Tst := by
      intro Tst b
      obtain ⟨Q, g, hQ, hg, hmem, hsurj⟩ := Stack.etaleSite_pullback_refineBySchemes S
        ((inducedFunctor (fun A : Stack.SchemeChartEtaleObjectData S => A.object)).map f) _ hR
      have hcover := Stack.etaleSchemeFamily_localLifting (fun i => (Q i).V)
        (fun i => Stack.EtaleSiteHom.φ (g i)) hQ hg hsurj Tst b
      refine AlgebraicGeometry.Scheme.fppfTopology.superset_covering (iSup_le fun i => ?_) hcover
      have := hQ i
      obtain ⟨Y, h', r, hr, e⟩ := hmem i
      cases hr with
      | of hu =>
        let C : I := mkC (Q i) (Q i).V.obj.reprX (Q i).V.obj.reprW.symm
        let p : ι := ⟨C, InducedCategory.homMk (g i),
          ⟨_, InducedCategory.homMk h', _, hu, InducedCategory.hom_ext e⟩⟩
        exact le_iSup (fun p : ι =>
          Presheaf.imageSieve (Stack.EtaleSiteHom.φ p.2.1.hom).hom b) p
    have hcompat : ∀ (p q : ι) (Tst : AlgebraicGeometry.Scheme.{u})
        (y₁ : (ob p.1).V.obj.obj (Opposite.op Tst))
        (y₂ : (ob q.1).V.obj.obj (Opposite.op Tst)),
        (Stack.EtaleSiteHom.φ p.2.1.hom).hom.app (Opposite.op Tst) y₁ =
          (Stack.EtaleSiteHom.φ q.2.1.hom).hom.app (Opposite.op Tst) y₂ →
        (x p.2.1 p.2.2).hom.app (Opposite.op Tst) y₁ =
          (x q.2.1 q.2.2).hom.app (Opposite.op Tst) y₂ := by
      rintro ⟨C₁, h₁, hh₁⟩ ⟨C₂, h₂, hh₂⟩ Tst y₁ y₂ e
      obtain ⟨P, p₁, p₂, hc, -, hpb⟩ := Stack.underlyingPresheafOverlapPullback S (ob C₁) (ob C₂) (ob B)
        h₁.hom h₂.hom
      let chartIso : ∀ C : I, (ob C).V.obj ≅ yoneda.obj (Stack.SchemeChartEtaleObjectData.U C) :=
        fun C => (ObjectProperty.ι _).mapIso (Stack.SchemeChartEtaleObjectData.chart C)
      let e₁ := chartIso C₁
      let e₂ := chartIso C₂
      let eB := chartIso B
      let a := yoneda.preimage (e₁.inv ≫ (Stack.EtaleSiteHom.φ h₁.hom).hom ≫ eB.hom)
      let b := yoneda.preimage (e₂.inv ≫ (Stack.EtaleSiteHom.φ h₂.hom).hom ≫ eB.hom)
      have hY := (IsPullback.of_hasPullback a b).map yoneda
      have hpb' : IsPullback ((Stack.EtaleSiteHom.φ p₁).hom ≫ e₁.hom)
          ((Stack.EtaleSiteHom.φ p₂).hom ≫ e₂.hom) (yoneda.map a) (yoneda.map b) :=
        IsPullback.of_iso hpb (Iso.refl _) e₁ e₂ eB (by simp) (by simp) (by simp [a]) (by simp [b])
      let eP : P.V.obj ≅ yoneda.obj (CategoryTheory.Limits.pullback a b) :=
        hpb'.isoIsPullback _ _ hY
      have hT := hpb.map ((CategoryTheory.evaluation _ _).obj (Opposite.op Tst))
      obtain ⟨z, rfl, rfl⟩ := CategoryTheory.Limits.Types.exists_of_isPullback hT y₁ y₂ e
      let C : I := mkC P _ eP
      have hxc := hx (Y₁ := C₁) (Y₂ := C₂) (Z := C) (InducedCategory.homMk p₁)
        (InducedCategory.homMk p₂) hh₁ hh₂ (InducedCategory.hom_ext hc)
      exact congrArg (fun θ : P.V ⟶ T => θ.hom.app (Opposite.op Tst) z) hxc
    have glue : ∃! t : (ob B).V ⟶ T, ∀ p : ι,
        Stack.EtaleSiteHom.φ p.2.1.hom ≫ t = x p.2.1 p.2.2 := by
      have hT : Presieve.IsSheaf AlgebraicGeometry.Scheme.fppfTopology.{u} T.obj :=
        (isSheaf_iff_isSheaf_of_type _ _).1 T.property.isSheaf
      have hmem : ∀ {Tst : AlgebraicGeometry.Scheme.{u}} (b : (ob B).V.obj.obj (Opposite.op Tst))
          {T' : AlgebraicGeometry.Scheme.{u}} (h : T' ⟶ Tst),
          (⨆ p : ι, Presheaf.imageSieve (Stack.EtaleSiteHom.φ p.2.1.hom).hom b).arrows h →
            ∃ p : ι, ∃ y : (ob p.1).V.obj.obj (Opposite.op T'),
              (Stack.EtaleSiteHom.φ p.2.1.hom).hom.app (Opposite.op T') y =
                (ob B).V.obj.map h.op b := by
        intro Tst b T' h hh
        obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hh
        exact ⟨p, hp⟩
      let val (p : ι) {Tst : AlgebraicGeometry.Scheme.{u}}
          (y : (ob p.1).V.obj.obj (Opposite.op Tst)) : T.obj.obj (Opposite.op Tst) :=
        (x p.2.1 p.2.2).hom.app (Opposite.op Tst) y
      have val_map : ∀ (p : ι) {Tst T' : AlgebraicGeometry.Scheme.{u}} (k : T' ⟶ Tst)
          (y : (ob p.1).V.obj.obj (Opposite.op Tst)),
          T.obj.map k.op (val p y) = val p ((ob p.1).V.obj.map k.op y) := by
        intro p Tst T' k y
        exact ((x p.2.1 p.2.2).hom.naturality_apply k.op y).symm
      have hglue : ∀ {Tst : AlgebraicGeometry.Scheme.{u}} (b : (ob B).V.obj.obj (Opposite.op Tst)),
          ∃ t : T.obj.obj (Opposite.op Tst),
            ∀ {T' : AlgebraicGeometry.Scheme.{u}} (h : T' ⟶ Tst) (p : ι)
              (y : (ob p.1).V.obj.obj (Opposite.op T')),
              (Stack.EtaleSiteHom.φ p.2.1.hom).hom.app (Opposite.op T') y =
                (ob B).V.obj.map h.op b → T.obj.map h.op t = val p y := by
        intro Tst b
        let S := ⨆ p : ι, Presheaf.imageSieve (Stack.EtaleSiteHom.φ p.2.1.hom).hom b
        let fam : Presieve.FamilyOfElements T.obj S.arrows :=
          fun T' h hh => val (hmem b h hh).choose (hmem b h hh).choose_spec.choose
        have fam_spec : ∀ {T' : AlgebraicGeometry.Scheme.{u}} (h : T' ⟶ Tst) (hh : S.arrows h)
            (p : ι) (y : (ob p.1).V.obj.obj (Opposite.op T')),
            (Stack.EtaleSiteHom.φ p.2.1.hom).hom.app (Opposite.op T') y =
              (ob B).V.obj.map h.op b → fam h hh = val p y := by
          intro T' h hh p y hy
          exact hcompat (hmem b h hh).choose p T' (hmem b h hh).choose_spec.choose y
            ((hmem b h hh).choose_spec.choose_spec.trans hy.symm)
        have hcomp : fam.Compatible := by
          rw [Presieve.compatible_iff_sieveCompatible]
          intro Y Z h k hh
          obtain ⟨p, y, hy⟩ := hmem b h hh
          rw [fam_spec h hh p y hy, val_map]
          refine fam_spec _ (S.downward_closed hh k) p _ ?_
          rw [NatTrans.naturality_apply (Stack.EtaleSiteHom.φ p.2.1.hom).hom k.op y, hy,
            op_comp, Functor.map_comp]
          rfl
        refine ⟨(hT _ (hcov Tst b)).amalgamate fam hcomp, ?_⟩
        intro T' h p y hy
        have hh : S.arrows h := ⟨_, ⟨p, rfl⟩, ⟨y, hy⟩⟩
        exact ((hT _ (hcov Tst b)).valid_glue hcomp h hh).trans (fam_spec h hh p y hy)
      choose t ht using fun j : (ob B).V.obj.Elements => hglue (Tst := j.1.unop) j.2
      have tmem : ∀ {j j' : (ob B).V.obj.Elements} (φ : j ⟶ j'), T.obj.map φ.1 (t j) = t j' := by
        intro j j' φ
        refine (hT _ (hcov j'.1.unop j'.2)).isSeparatedFor.ext fun T' k hk => ?_
        obtain ⟨p, y, hy⟩ := hmem j'.2 k hk
        have hy' : (Stack.EtaleSiteHom.φ p.2.1.hom).hom.app (Opposite.op T') y =
            (ob B).V.obj.map (k ≫ φ.1.unop).op j.2 := by
          refine hy.trans ((congrArg ((ob B).V.obj.map k.op) φ.2.symm).trans ?_)
          rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp]
          rfl
        have e1 : T.obj.map (k ≫ φ.1.unop).op (t j) = T.obj.map k.op (T.obj.map φ.1 (t j)) := by
          rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp]
          rfl
        exact e1.symm.trans ((ht j _ p y hy').trans (ht j' k p y hy).symm)
      let tNat : (ob B).V.obj ⟶ T.obj :=
        { app := fun X => ↾fun b => t (Functor.elementsMk _ X b)
          naturality := by
            intro X Y φ
            refine ConcreteCategory.hom_ext _ _ fun b => ?_
            exact (tmem (show Functor.elementsMk (ob B).V.obj X b ⟶
              Functor.elementsMk (ob B).V.obj Y ((ob B).V.obj.map φ b) from ⟨φ, rfl⟩)).symm }
      let tAlg : (ob B).V ⟶ T := ObjectProperty.homMk tNat
      have htAlg : ∀ p : ι, Stack.EtaleSiteHom.φ p.2.1.hom ≫ tAlg = x p.2.1 p.2.2 := by
        intro p
        refine ObjectProperty.hom_ext _ ?_
        ext X y
        have h1 := ht (Functor.elementsMk (ob B).V.obj X
            ((Stack.EtaleSiteHom.φ p.2.1.hom).hom.app X y)) (𝟙 X.unop) p y (by simp)
        show t (Functor.elementsMk (ob B).V.obj X
            ((Stack.EtaleSiteHom.φ p.2.1.hom).hom.app X y)) = val p y
        simpa using h1
      refine ⟨tAlg, htAlg, fun t' ht' => ?_⟩
      refine ObjectProperty.hom_ext _ ?_
      ext X b
      refine (hT _ (hcov X.unop b)).isSeparatedFor.ext fun T' k hk => ?_
      obtain ⟨p, y, hy⟩ := hmem b k hk
      have e1 : T.obj.map k.op (t'.hom.app X b) =
          t'.hom.app (Opposite.op T') ((ob B).V.obj.map k.op b) :=
        (t'.hom.naturality_apply k.op b).symm
      have e2 : t'.hom.app (Opposite.op T') ((ob B).V.obj.map k.op b) = val p y := by
        rw [← hy]
        exact congrArg (fun θ : (ob p.1).V ⟶ T => θ.hom.app (Opposite.op T') y) (ht' p)
      exact e1.trans (e2.trans (ht (Functor.elementsMk (ob B).V.obj X b) k p y hy).symm)
    obtain ⟨t, ht, huniq⟩ := glue
    exact ⟨t, fun C h hh => ht ⟨C, h, hh⟩, fun t' ht' => huniq t' fun p => ht' p.2.1 p.2.2⟩
  -- The presheaf of B-morphisms from the lifted charts to `Over.mk p` is a sheaf:
  -- a fibre of the hom presheaf, checked by separatedness for maps to `B`.
  let QC : (InducedCategory (Stack.AlgebraicSpaceEtaleObject
        (Stack.ofAlgSpace C.left).toSchPseudofunctor)
      Stack.SchemeChartEtaleObjectData.object)ᵒᵖ ⥤ Type (u + 1) :=
    { obj := fun A => overV'.obj A.unop ⟶ (Over.mk p : Over B)
      map := fun i => ↾fun g => overV'.map i.unop ≫ g
      map_id := by
        intro A
        refine ConcreteCategory.hom_ext _ _ fun g => ?_
        simp
      map_comp := by
        intro A B C i k
        refine ConcreteCategory.hom_ext _ _ fun g => ?_
        show overV'.map ((i ≫ k).unop) ≫ g = overV'.map k.unop ≫ (overV'.map i.unop ≫ g)
        rw [unop_comp, Functor.map_comp, Category.assoc] }
  have hQC : Presieve.IsSheaf
      (Stack.schemeObjectSite (Stack.ofAlgSpace C.left).toSchPseudofunctor) QC := by
    intro U0 S hS x hx
    obtain ⟨gL, hgL, huniqL⟩ := (homSheaf C.left (Over.mk p).left S hS)
      (fun Y f hf => (x f hf).left) (by
        intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
        exact congrArg Over.Hom.left (hx g₁ g₂ h₁ h₂ e))
    have hover : gL ≫ p = (overV'.obj U0).hom := by
      refine (homSheaf C.left B S hS).isSeparatedFor.ext (t₁ := gL ≫ p)
        (t₂ := (overV'.obj U0).hom) fun {Y} f hf => ?_
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (hgL f hf))).trans
        ((x f hf).w.trans (overV'.map f).w.symm)
    let gOver : overV'.obj U0 ⟶ Over.mk p := Over.homMk gL hover
    refine ⟨gOver, fun {Y} f hf => ?_, fun g' hg' => ?_⟩
    · refine Over.OverMorphism.ext ?_
      show Stack.EtaleSiteHom.φ f.hom ≫ gL = (x f hf).left
      exact hgL f hf
    · refine Over.OverMorphism.ext ?_
      refine huniqL g'.left fun {Y} f hf => ?_
      show Stack.EtaleSiteHom.φ f.hom ≫ g'.left = (x f hf).left
      exact congrArg Over.Hom.left (hg' f hf)
  have hcont : lift.functor.IsContinuous
      (Stack.schemeObjectSite (Stack.ofAlgSpace C₀.left).toSchPseudofunctor)
      (Stack.schemeObjectSite (Stack.ofAlgSpace C.left).toSchPseudofunctor) :=
    (Classical.choose_spec comparisons).2.2.2.1
  haveI : lift.functor.IsContinuous
      (Stack.schemeObjectSite (Stack.ofAlgSpace C₀.left).toSchPseudofunctor)
      (Stack.schemeObjectSite (Stack.ofAlgSpace C.left).toSchPseudofunctor) := hcont
  have hQ0 : Presieve.IsSheaf
      (Stack.schemeObjectSite (Stack.ofAlgSpace C₀.left).toSchPseudofunctor)
      (lift.functor.op ⋙ QC) :=
    Functor.op_comp_isSheaf_of_types lift.functor _ _
      ⟨QC, (isSheaf_iff_isSheaf_of_type _ _).2 hQC⟩
  -- Final fibre: impose the restriction along `comparisonOver`.
  intro U0 S hS x hx
  obtain ⟨g0, hg0, huniq0⟩ := (hQ0 S hS) (fun Y f hf => (x f hf).1) (by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
    exact congrArg Subtype.val (hx g₁ g₂ h₁ h₂ e))
  have hcond : comparisonOver.app U0 ≫ g0 =
      (vOver ≫ (Functor.const _).map f).app U0 := by
    refine Over.OverMorphism.ext ?_
    refine (homSheaf C₀.left (Over.mk p).left S hS).isSeparatedFor.ext
      (t₁ := (comparisonOver.app U0 ≫ g0).left)
      (t₂ := ((vOver ≫ (Functor.const _).map f).app U0).left) fun {Y} i hi => ?_
    show (overV.map i).left ≫ (comparison.app U0 ≫ g0.left) =
      (overV.map i).left ≫ ((vOver ≫ (Functor.const _).map f).app U0).left
    trans ((overV.map i).left ≫ comparison.app U0) ≫ g0.left
    · exact (Category.assoc _ _ _).symm
    trans (comparison.app Y ≫ (overV'.map (lift.functor.map i)).left) ≫ g0.left
    · congr 1
      exact comparison.naturality i
    trans comparison.app Y ≫ ((overV'.map (lift.functor.map i)).left ≫ g0.left)
    · exact Category.assoc _ _ _
    trans comparison.app Y ≫ (x i hi).1.left
    · congr 1
      exact congrArg Over.Hom.left (hg0 i hi)
    trans ((vOver ≫ (Functor.const _).map f).app Y).left
    · exact congrArg Over.Hom.left (x i hi).2
    have h2 : (overV.map i).left ≫ (vOver.app U0).left = (vOver.app Y).left :=
      (congrArg Over.Hom.left (vOver.naturality i)).trans (by
        show (vOver.app Y).left ≫ (((Functor.const _).obj C₀).map i).left =
          (vOver.app Y).left
        rw [Functor.const_obj_map, Over.id_left]
        exact Category.comp_id _)
    exact (congrArg (· ≫ f.left) h2.symm).trans (Category.assoc _ _ _)
  refine ⟨⟨g0, hcond⟩, fun {Y} f hf => ?_, fun s' hs => ?_⟩
  · exact Subtype.ext (hg0 f hf)
  · exact Subtype.ext (huniq0 s'.1 fun {Y} f hf => congrArg Subtype.val (hs f hf))

/-- A global lift of the fixed-source morphism is uniquely determined by its local lifts, and
every compatible family of local lifts comes from a global lift. -/
@[blueprint "sheaf_of_local_lifts_restriction_is_bijective"]
private theorem sheaf_of_local_lifts_restriction_is_bijective
    {B : AlgSpace.{u}} {C₀ C : Over B} {Y : Scheme.{u}}
    (p : AlgSpace.ofScheme.obj Y ⟶ B) (f : C₀ ⟶ Over.mk p) (j : C₀ ⟶ C)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.left.hom) :
    let invariance := Stack.exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj
    let lift := Classical.choose invariance
    let v := Classical.choose (Classical.choose_spec invariance)
    let v' := Classical.choose (Classical.choose_spec (Classical.choose_spec invariance))
    let comparisons := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec invariance))
    let comparison := Classical.choose comparisons
    let squares := (Classical.choose_spec comparisons).2.2.1
    let overV := Over.lift _ (v ≫ (Functor.const _).map C₀.hom)
    let overV' := Over.lift _ (v' ≫ (Functor.const _).map C.hom)
    let vOver : overV ⟶ (Functor.const _).obj C₀ :=
      { app U := Over.homMk (v.app U) rfl
        naturality _ _ i := Over.OverMorphism.ext (v.naturality i) }
    let vOver' : overV' ⟶ (Functor.const _).obj C :=
      { app U := Over.homMk (v'.app U) rfl
        naturality _ _ i := Over.OverMorphism.ext (v'.naturality i) }
    let comparisonOver : overV ⟶ lift.functor ⋙ overV' :=
      { app U := Over.homMk (comparison.app U) (by
          change comparison.app U ≫ (v'.app (lift.functor.obj U) ≫ C.hom) =
            v.app U ≫ C₀.hom
          rw [← Category.assoc, (squares U).w, Category.assoc, j.w])
        naturality _ _ i := Over.OverMorphism.ext (comparison.naturality i) }
    let localLifts := presheafOfLocalLifts (vOver ≫ (Functor.const _).map f) comparisonOver
    Function.Bijective
      (fun f' : {g : C ⟶ Over.mk p // j ≫ g = f} =>
        (⟨fun U => ⟨vOver'.app (lift.functor.obj U.unop) ≫ f'.val, by
            apply Over.OverMorphism.ext
            change comparison.app U.unop ≫ (v'.app (lift.functor.obj U.unop) ≫ f'.val.left) =
              v.app U.unop ≫ f.left
            have restricts : j.left ≫ f'.val.left = f.left :=
              congrArg Over.Hom.left f'.property
            rw [← Category.assoc, (squares U.unop).w, Category.assoc, restricts]⟩,
          fun {U W} i => Subtype.ext (by
            change overV'.map (lift.functor.map i.unop) ≫
                (vOver'.app (lift.functor.obj U.unop) ≫ f'.val) =
              vOver'.app (lift.functor.obj W.unop) ≫ f'.val
            have commutes :
                overV'.map (lift.functor.map i.unop) ≫
                    vOver'.app (lift.functor.obj U.unop) =
                  vOver'.app (lift.functor.obj W.unop) ≫ 𝟙 C :=
              vOver'.naturality (lift.functor.map i.unop)
            exact (Category.assoc _ _ _).symm.trans
              (congrArg (fun h => h ≫ f'.val) (commutes.trans (Category.comp_id _))))⟩ :
          localLifts.sections)) := by
  intro invariance lift v v' comparisons comparison squares overV overV' vOver vOver'
    comparisonOver localLifts
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec invariance)))
  have hvC0 := hspec.1
  have hvC := hspec.2.1
  have hsq := hspec.2.2.1
  have homOf_ofP : ∀ {P Q : Scheme.{u}ᵒᵖ ⥤ Type u} (a : P ⟶ Q),
      Stack.homOfStrongTrans (Pseudofunctor.ofPresheafMap a) = a := by
    intro P Q a
    ext T x
    exact Stack.homOfStrongTrans_app _ _ _
  let chartOf : ∀ {W : AlgSpace.{u}} {Y : Scheme.{u}} (a : yoneda.obj Y ⟶ W.obj),
      MorphismProperty.presheaf @Etale a →
      Stack.SchemeChartEtaleObjectData (Stack.ofAlgSpace W).toSchPseudofunctor :=
    fun {W Y} a ha => ⟨⟨AlgSpace.ofScheme.obj Y, Stack.ofPresheafHom a,
      Stack.isRepresentableEtale_of_presheaf a ha⟩, Y, Iso.refl _⟩
  let chartHomOf : ∀ {W : AlgSpace.{u}} {Y₁ Y₂ : Scheme.{u}}
      {a₁ : yoneda.obj Y₁ ⟶ W.obj} {a₂ : yoneda.obj Y₂ ⟶ W.obj}
      (ha₁ : MorphismProperty.presheaf @Etale a₁) (ha₂ : MorphismProperty.presheaf @Etale a₂)
      (φ : Y₁ ⟶ Y₂) (hφ : yoneda.map φ ≫ a₂ = a₁),
      Stack.EtaleSiteHom (chartOf a₁ ha₁).object (chartOf a₂ ha₂).object := by
    intro W Y₁ Y₂ a₁ a₂ ha₁ ha₂ φ hφ
    refine Stack.EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map φ) (fun T x => ?_)
      (fun u x => ?_)
    · apply eqToIso
      show ULift.up (Discrete.mk (a₁.app T x)) =
        ULift.up (Discrete.mk (a₂.app T ((AlgSpace.ofScheme.map φ).hom.app T x)))
      congr 2
      have h := congrArg (fun α : yoneda.obj Y₁ ⟶ W.obj => α.app T x) hφ
      simp only [NatTrans.comp_app] at h
      rw [AlgSpace.ofScheme_map_hom]
      exact h.symm
    · apply Subsingleton.elim
  let chartHomGen : ∀ {W : AlgSpace.{u}} {Y : Scheme.{u}} {a : yoneda.obj Y ⟶ W.obj}
      (ha : MorphismProperty.presheaf @Etale a)
      (B : Stack.AlgebraicSpaceEtaleObject (Stack.ofAlgSpace W).toSchPseudofunctor)
      (ψ : AlgSpace.ofScheme.obj Y ⟶ B.V)
      (hψ : a = ψ.hom ≫ Stack.homOfStrongTrans B.v),
      Stack.EtaleSiteHom (chartOf a ha).object B := by
    intro W Y a ha B ψ hψ
    refine Stack.EtaleSiteHom.ofComponents ψ (fun T x => ?_) (fun u x => ?_)
    · apply eqToIso
      show ULift.up (Discrete.mk (a.app T x)) =
        ULift.up (Discrete.mk ((Stack.homOfStrongTrans B.v).app T (ψ.hom.app T x)))
      congr 2
      have h := congrArg (fun α : yoneda.obj Y ⟶ W.obj => α.app T x) hψ
      simp only [NatTrans.comp_app] at h
      exact h
    · apply Subsingleton.elim
  have presheafEtale_chart : ∀ (A : Stack.SchemeChartEtaleObjectData
        (Stack.ofAlgSpace C.left).toSchPseudofunctor),
      MorphismProperty.presheaf @Etale (A.chart.inv.hom ≫ Stack.homOfStrongTrans A.object.v) := by
    intro A
    have hr : yoneda.relativelyRepresentable
        (A.chart.inv.hom ≫ Stack.homOfStrongTrans A.object.v) :=
      C.left.property.representableDiagonal.relativelyRepresentable _
    have : MorphismProperty.RespectsIso @Etale.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    refine MorphismProperty.relative_of_snd hr (fun {T} g => ?_)
    obtain ⟨R', hR'⟩ := A.object.isEtale.2.2 T (Stack.ofPresheafHom g)
    have hp : IsPullback (yoneda.map (hr.fst' g) ≫ A.chart.inv.hom) (yoneda.map (hr.snd g))
        (Stack.homOfStrongTrans A.object.v)
        (Stack.homOfStrongTrans (Stack.ofPresheafHom g)) := by
      have h := hr.isPullback' g
      refine IsPullback.of_iso h (Iso.refl _) (AlgSpace.toPresheaf.mapIso A.chart).symm
        (Iso.refl _) (Iso.refl _) (by simp)
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
        (by simp [homOf_ofP])
    obtain ⟨R0, e0, hbase0⟩ := Stack.exists_spaceRep_toBase_eq (X := A.object.V) (Y := C.left)
      (m := A.object.v) (t := Stack.ofPresheafHom g) (IsAlgebraicSpace.yoneda_obj _) hp
    obtain ⟨φ, hφ⟩ := Stack.spaceRep_space_iso R' R0
    obtain ⟨π, hπ⟩ := (Stack.holdsViaSome_iff_exists R'.toBase).1 hR'
    have hbase : R'.toBase = φ.hom ≫ eqToHom e0 ≫ yoneda.map (hr.snd g) := by
      rw [← hφ, hbase0]
    have hatlas : EtaleAtlas (π.a ≫ φ.hom ≫ eqToHom e0) := by
      have h := π.isEtaleAtlas.comp_iso (φ ≪≫ eqToIso e0)
      simpa using h
    have hu : Etale (yoneda.preimage (π.a ≫ φ.hom ≫ eqToHom e0)) ∧
        Surjective (yoneda.preimage (π.a ≫ φ.hom ≫ eqToHom e0)) := by
      have h := (etaleAtlas_yoneda_map_iff
        (yoneda.preimage (π.a ≫ φ.hom ≫ eqToHom e0))).1
      rw [yoneda.map_preimage] at h
      exact h hatlas
    have hpre : yoneda.preimage (π.a ≫ R'.toBase) =
        yoneda.preimage (π.a ≫ φ.hom ≫ eqToHom e0) ≫ hr.snd g := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, hbase,
        show yoneda.map (yoneda.preimage (π.a ≫ φ.hom ≫ eqToHom e0) ≫ hr.snd g) =
          yoneda.map (yoneda.preimage (π.a ≫ φ.hom ≫ eqToHom e0)) ≫
            yoneda.map (hr.snd g) from Functor.map_comp _ _ _,
        yoneda.map_preimage]
      simp only [Category.assoc]
    rw [hpre] at hπ
    exact SmoothArtin.etale_surjective_precomposition_cancellation _ _ hu.1 hu.2 hπ
  have hv'_chartOf : ∀ {Y : Scheme.{u}} (a : yoneda.obj Y ⟶ C.left.obj)
      (ha : MorphismProperty.presheaf @Etale a), (v'.app (chartOf a ha)).hom = a := by
    intro Y a ha
    rw [hvC (chartOf a ha)]
    exact homOf_ofP a
  obtain ⟨Ua, aa, haa⟩ := C.left.property.exists_etaleAtlas
  refine ⟨?_, ?_⟩
  · intro g1 g2 hge
    let U0 := lift.inverse.obj (chartOf aa haa.etale)
    have hval : vOver'.app (lift.functor.obj U0) ≫ g1.val =
        vOver'.app (lift.functor.obj U0) ≫ g2.val := by
      have h2 := congrFun (congrArg Subtype.val hge) (Opposite.op U0)
      exact congrArg Subtype.val h2
    have happ : vOver'.app (lift.functor.obj U0) =
        overV'.map (lift.counitIso.app (chartOf aa haa.etale)).hom ≫
          vOver'.app (chartOf aa haa.etale) := by
      have h := (vOver'.naturality (lift.counitIso.app (chartOf aa haa.etale)).hom).symm
      rw [Functor.const_obj_map] at h
      simp only [Category.comp_id] at h
      exact h
    have h2 : overV'.map (lift.counitIso.app (chartOf aa haa.etale)).hom ≫
        (vOver'.app (chartOf aa haa.etale) ≫ g1.val) =
        overV'.map (lift.counitIso.app (chartOf aa haa.etale)).hom ≫
          (vOver'.app (chartOf aa haa.etale) ≫ g2.val) := by
      rw [← Category.assoc, ← Category.assoc, ← happ]
      exact hval
    have h3 : vOver'.app (chartOf aa haa.etale) ≫ g1.val =
        vOver'.app (chartOf aa haa.etale) ≫ g2.val := by
      have h4 := congrArg
        (fun h => (overV'.mapIso (lift.counitIso.app (chartOf aa haa.etale))).inv ≫ h) h2
      simpa using h4
    have hleft3 : v'.app (chartOf aa haa.etale) ≫ g1.val.left =
        v'.app (chartOf aa haa.etale) ≫ g2.val.left :=
      congrArg Over.Hom.left h3
    have hpres : aa ≫ g1.val.left.hom = aa ≫ g2.val.left.hom := by
      have hh := congrArg (fun f : (chartOf aa haa.etale).object.V ⟶ (Over.mk p).left => f.hom)
        hleft3
      simp only [ObjectProperty.FullSubcategory.comp_hom, hv'_chartOf aa haa.etale] at hh
      exact hh
    have hhom : g1.val.left.hom = g2.val.left.hom :=
      Stack.etaleAtlas_hom_ext haa (Over.mk p).left.property.isSheaf hpres
    have hleftEq : g1.val.left = g2.val.left :=
      ObjectProperty.hom_ext _ hhom
    exact Subtype.ext (Over.OverMorphism.ext hleftEq)
  · intro s
    let t : ∀ W, overV'.obj W ⟶ Over.mk p := fun W =>
      overV'.map (lift.counitIso.inv.app W) ≫
        (s.val (Opposite.op (lift.inverse.obj W))).val
    have hsval : ∀ {U1 U2} (i : U1 ⟶ U2),
        overV'.map (lift.functor.map i) ≫ (s.val (Opposite.op U2)).val =
          (s.val (Opposite.op U1)).val := by
      intro U1 U2 i
      exact congrArg Subtype.val (s.property i.op)
    have htcompat : ∀ {W1 W2} (i : W1 ⟶ W2), overV'.map i ≫ t W2 = t W1 := by
      intro W1 W2 i
      have hnat : i ≫ lift.counitIso.inv.app W2 =
          lift.counitIso.inv.app W1 ≫ lift.functor.map (lift.inverse.map i) := by
        have h := lift.counit_naturality i
        show i ≫ (lift.counitIso.app W2).inv =
          (lift.counitIso.app W1).inv ≫ lift.functor.map (lift.inverse.map i)
        rw [Iso.comp_inv_eq]
        simp [h]
      show overV'.map i ≫ (overV'.map (lift.counitIso.inv.app W2) ≫
          (s.val (Opposite.op (lift.inverse.obj W2))).val) =
        overV'.map (lift.counitIso.inv.app W1) ≫
          (s.val (Opposite.op (lift.inverse.obj W1))).val
      rw [← Category.assoc, ← overV'.map_comp, hnat, overV'.map_comp, Category.assoc,
        hsval (lift.inverse.map i)]
    have htlift : ∀ U0, t (lift.functor.obj U0) = (s.val (Opposite.op U0)).val := by
      intro U0
      have htri : lift.functor.map (lift.unitIso.hom.app U0) =
          (lift.counitIso.app (lift.functor.obj U0)).inv := by
        rw [← IsIso.Iso.inv_hom (lift.counitIso.app (lift.functor.obj U0))]
        apply IsIso.eq_inv_of_hom_inv_id
        simp only [Iso.app_hom]
        rw [lift.counit_app_functor, ← Functor.map_comp]
        simp
      show overV'.map (lift.counitIso.app (lift.functor.obj U0)).inv ≫
          (s.val (Opposite.op (lift.inverse.obj (lift.functor.obj U0)))).val = _
      rw [← htri]
      exact hsval (lift.unitIso.hom.app U0)
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    let hrC := haa.relativelyRepresentable
    let Wa := chartOf aa haa.etale
    let φpre : yoneda.obj Ua ⟶ (Over.mk p).left.obj := (t Wa).left.hom
    have haR : MorphismProperty.presheaf @Etale (yoneda.map (hrC.snd aa) ≫ aa) :=
      MorphismProperty.comp_mem _ _ _
        (MorphismProperty.relative_map (haa.etale_snd aa)) haa.etale
    let WR := chartOf (yoneda.map (hrC.snd aa) ≫ aa) haR
    have hfst : yoneda.map (hrC.fst' aa) ≫ aa = yoneda.map (hrC.snd aa) ≫ aa := by
      have h := hrC.w aa
      rw [← hrC.map_fst'] at h
      exact h
    have hφpre : yoneda.map (hrC.fst' aa) ≫ φpre = yoneda.map (hrC.snd aa) ≫ φpre := by
      have hS := htcompat (W1 := WR) (W2 := Wa)
        (InducedCategory.homMk (chartHomOf haR haa.etale (hrC.snd aa) rfl))
      have hT := htcompat (W1 := WR) (W2 := Wa)
        (InducedCategory.homMk (chartHomOf haR haa.etale (hrC.fst' aa) hfst))
      have hSleft : (overV'.map (InducedCategory.homMk
            (chartHomOf haR haa.etale (hrC.snd aa) rfl))).left ≫ (t Wa).left =
          (t WR).left := congrArg Over.Hom.left hS
      have hTleft : (overV'.map (InducedCategory.homMk
            (chartHomOf haR haa.etale (hrC.fst' aa) hfst))).left ≫ (t Wa).left =
          (t WR).left := congrArg Over.Hom.left hT
      have eS : yoneda.map (hrC.snd aa) ≫ φpre = (t WR).left.hom := by
        have hh := congrArg (fun q => q.hom) hSleft
        show yoneda.map (hrC.snd aa) ≫ (t Wa).left.hom = (t WR).left.hom
        exact hh
      have eT : yoneda.map (hrC.fst' aa) ≫ φpre = (t WR).left.hom := by
        have hh := congrArg (fun q => q.hom) hTleft
        show yoneda.map (hrC.fst' aa) ≫ (t Wa).left.hom = (t WR).left.hom
        exact hh
      exact eT.trans eS.symm
    let hTp := (Over.mk p).left.property.isSheaf
    let hC := C.left.property.isSheaf
    have hcond : Scheme.fppfTopology.uliftYoneda.map (hrC.fst' aa) ≫
        atlasSheafHom hTp φpre =
        Scheme.fppfTopology.uliftYoneda.map (hrC.snd aa) ≫ atlasSheafHom hTp φpre := by
      rw [uliftYoneda_map_atlasSheafHom, uliftYoneda_map_atlasSheafHom, hφpre]
    let descMap := TauCeti.CategoryTheory.quotientSheaf.desc (atlasSheafHom hTp φpre) hcond
    have hπdesc : TauCeti.CategoryTheory.quotientSheaf.π Scheme.fppfTopology
        (hrC.snd aa) (hrC.fst' aa) ≫ descMap = atlasSheafHom hTp φpre :=
      TauCeti.CategoryTheory.quotientSheaf.π_desc _ _
    let eC := TauCeti.AlgebraicGeometry.Spaces.spacePresentation hC haa
    have hπe : TauCeti.CategoryTheory.quotientSheaf.π Scheme.fppfTopology
        (hrC.snd aa) (hrC.fst' aa) ≫ eC.hom = atlasSheafHom hC aa :=
      TauCeti.AlgebraicGeometry.Spaces.π_spacePresentation_hom haa
    let gSheafUlift : uliftSheaf hC ⟶ uliftSheaf hTp := eC.inv ≫ descMap
    have hgAtlasSheaf : atlasSheafHom hC aa ≫ gSheafUlift = atlasSheafHom hTp φpre := by
      calc atlasSheafHom hC aa ≫ gSheafUlift =
            (TauCeti.CategoryTheory.quotientSheaf.π Scheme.fppfTopology
              (hrC.snd aa) (hrC.fst' aa) ≫ eC.hom) ≫ (eC.inv ≫ descMap) := by
            rw [← hπe]
        _ = TauCeti.CategoryTheory.quotientSheaf.π Scheme.fppfTopology
              (hrC.snd aa) (hrC.fst' aa) ≫ descMap := by
            simp [Category.assoc]
        _ = atlasSheafHom hTp φpre := hπdesc
    let FC := sheafCompose Scheme.fppfTopology uliftFunctor.{u + 1, u}
    have hFF : FC.FullyFaithful :=
      fullyFaithfulSheafCompose Scheme.fppfTopology fullyFaithfulULiftFunctor
    let gSheaf : (⟨C.left.obj, hC⟩ : Sheaf Scheme.fppfTopology (Type u)) ⟶
        ⟨(Over.mk p).left.obj, hTp⟩ :=
      hFF.homEquiv.symm gSheafUlift
    have hgSheafMap : FC.map gSheaf = gSheafUlift :=
      hFF.homEquiv.apply_symm_apply gSheafUlift
    let gpre : C.left.obj ⟶ (Over.mk p).left.obj := gSheaf.hom
    have hgpre : aa ≫ gpre = φpre := by
      have h2 : FC.map (ObjectProperty.homMk aa ≫ gSheaf) =
          FC.map (ObjectProperty.homMk φpre :
            Scheme.fppfTopology.yoneda.obj Ua ⟶ ⟨(Over.mk p).left.obj, hTp⟩) := by
        rw [Functor.map_comp, hgSheafMap]
        exact hgAtlasSheaf
      have h3 := hFF.homEquiv.injective h2
      have h4 := congrArg (fun q => q.hom) h3
      show aa ≫ gSheaf.hom = φpre
      simpa using h4
    let gLeft : C.left ⟶ (Over.mk p).left := ObjectProperty.homMk gpre
    have hgov : gLeft ≫ p = C.hom := by
      refine ObjectProperty.hom_ext _ ?_
      simp only [ObjectProperty.FullSubcategory.comp_hom]
      show gpre ≫ p.hom = C.hom.hom
      refine Stack.etaleAtlas_hom_ext haa B.property.isSheaf ?_
      have htWa : (t Wa).left ≫ p = v'.app Wa ≫ C.hom := (t Wa).w
      have htWa2 : φpre ≫ p.hom = aa ≫ C.hom.hom := by
        have hvWa : (v'.app Wa).hom = aa := hv'_chartOf aa haa.etale
        have hh := congrArg (fun q : Wa.object.V ⟶ B => q.hom) htWa
        simp only [ObjectProperty.FullSubcategory.comp_hom, hvWa] at hh
        exact hh
      rw [← Category.assoc, hgpre]
      exact htWa2
    let gOver : C ⟶ Over.mk p := Over.homMk gLeft hgov
    have hrecovery : ∀ W, v'.app W ≫ gLeft = (t W).left := by
      intro W
      have haWmap : MorphismProperty.presheaf @Etale
          (W.chart.inv.hom ≫ (v'.app W).hom) := by
        have h := presheafEtale_chart W
        rwa [← hvC W] at h
      let aW : yoneda.obj W.U ⟶ C.left.obj := W.chart.inv.hom ≫ (v'.app W).hom
      let Psch := hrC.pullback aW
      let pfst : Psch ⟶ Ua := hrC.fst' aW
      let psnd : Psch ⟶ W.U := hrC.snd aW
      have hPeq : yoneda.map pfst ≫ aa = yoneda.map psnd ≫ aW := by
        have h := hrC.w aW
        rw [← hrC.map_fst'] at h
        exact h
      have haP : MorphismProperty.presheaf @Etale (yoneda.map pfst ≫ aa) := by
        rw [hPeq]
        exact MorphismProperty.comp_mem _ _ _
          (MorphismProperty.relative_map (haa.etale_snd aW)) haWmap
      let WP := chartOf (yoneda.map pfst ≫ aa) haP
      have hψ : yoneda.map pfst ≫ aa =
          (AlgSpace.ofScheme.map psnd ≫ W.chart.inv).hom ≫
            Stack.homOfStrongTrans W.object.v := by
        simp only [AlgSpace.ofScheme_map_hom, ObjectProperty.FullSubcategory.comp_hom,
          ← hvC W]
        exact hPeq
      have hPW := htcompat (W1 := WP) (W2 := W)
        (InducedCategory.homMk (chartHomGen haP W.object
          (AlgSpace.ofScheme.map psnd ≫ W.chart.inv) hψ))
      have hPA := htcompat (W1 := WP) (W2 := Wa)
        (InducedCategory.homMk (chartHomOf haP haa.etale pfst rfl))
      have hPWleft : (overV'.map (InducedCategory.homMk (chartHomGen haP W.object
            (AlgSpace.ofScheme.map psnd ≫ W.chart.inv) hψ))).left ≫ (t W).left =
          (t WP).left := congrArg Over.Hom.left hPW
      have hPAleft : (overV'.map (InducedCategory.homMk
            (chartHomOf haP haa.etale pfst rfl))).left ≫ (t Wa).left =
          (t WP).left := congrArg Over.Hom.left hPA
      have e1 : yoneda.map psnd ≫ W.chart.inv.hom ≫ (t W).left.hom = (t WP).left.hom := by
        have hh := congrArg (fun q => q.hom) hPWleft
        exact hh
      have e2 : yoneda.map pfst ≫ (t Wa).left.hom = (t WP).left.hom := by
        have hh := congrArg (fun q => q.hom) hPAleft
        exact hh
      have hPullback : yoneda.map psnd ≫
            (W.chart.inv.hom ≫ (v'.app W ≫ gLeft).hom) =
          yoneda.map psnd ≫ (W.chart.inv.hom ≫ (t W).left.hom) := by
        have eL : yoneda.map psnd ≫ W.chart.inv.hom ≫ (v'.app W ≫ gLeft).hom =
            (t WP).left.hom := by
          simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
          show yoneda.map psnd ≫ aW ≫ gLeft.hom = (t WP).left.hom
          rw [← Category.assoc, ← hPeq, Category.assoc]
          show yoneda.map pfst ≫ aa ≫ gpre = (t WP).left.hom
          rw [hgpre]
          exact e2
        rw [eL]
        exact e1.symm
      have hαβ : W.chart.inv.hom ≫ (v'.app W ≫ gLeft).hom =
          W.chart.inv.hom ≫ (t W).left.hom := by
        have hTp' : Presieve.IsSheaf Scheme.fppfTopology (Over.mk p).left.obj :=
          (isSheaf_iff_isSheaf_of_type _ _).1 hTp
        have hes : Etale psnd := haa.etale_snd aW
        have hsurj : Surjective psnd := haa.surjective_snd aW
        have hS : Sieve.generate (Presieve.singleton psnd) ∈
            Scheme.fppfTopology W.U :=
          Precoverage.generate_mem_toGrothendieck
            (Scheme.Hom.singleton_mem_fppfPrecoverage psnd)
        have key : (Over.mk p).left.obj.map psnd.op
            (yonedaEquiv (W.chart.inv.hom ≫ (v'.app W ≫ gLeft).hom)) =
            (Over.mk p).left.obj.map psnd.op
              (yonedaEquiv (W.chart.inv.hom ≫ (t W).left.hom)) := by
          rw [yonedaEquiv_naturality, yonedaEquiv_naturality, hPullback]
        apply yonedaEquiv.injective
        apply (hTp' _ hS).isSeparatedFor.ext
        rintro V k ⟨W', l, _, ⟨⟩, rfl⟩
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        exact congrArg _ key
      refine ObjectProperty.hom_ext _ ?_
      have hid : W.chart.hom.hom ≫ W.chart.inv.hom = 𝟙 W.object.V.obj := by
        have h := congrArg (fun q => q.hom) W.chart.hom_inv_id
        simpa using h
      have hh := congrArg (fun h => W.chart.hom.hom ≫ h) hαβ
      simp only [← Category.assoc, hid, Category.id_comp] at hh
      exact hh.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (t W).left.hom) hid).trans (Category.id_comp _)))
    have hjg : j ≫ gOver = f := by
      obtain ⟨U0a, a0, ha0⟩ := C₀.left.property.exists_etaleAtlas
      have hv0 : (v.app (chartOf a0 ha0.etale)).hom = a0 := by
        rw [hvC0 (chartOf a0 ha0.etale)]
        exact homOf_ofP a0
      have hcond : comparison.app (chartOf a0 ha0.etale) ≫
            (t (lift.functor.obj (chartOf a0 ha0.etale))).left =
          v.app (chartOf a0 ha0.etale) ≫ f.left := by
        have hc := (s.val (Opposite.op (chartOf a0 ha0.etale))).property
        rw [← htlift (chartOf a0 ha0.etale)] at hc
        exact congrArg Over.Hom.left hc
      have hsqw := congrArg
        (fun q : (chartOf a0 ha0.etale).object.V ⟶ C.left => q.hom)
        ((hsq (chartOf a0 ha0.etale)).w).symm
      simp only [ObjectProperty.FullSubcategory.comp_hom] at hsqw
      have hrec := congrArg
        (fun q : (lift.functor.obj (chartOf a0 ha0.etale)).object.V ⟶
          (Over.mk p).left => q.hom)
        (hrecovery (lift.functor.obj (chartOf a0 ha0.etale)))
      simp only [ObjectProperty.FullSubcategory.comp_hom] at hrec
      have hcondh := congrArg
        (fun q : (chartOf a0 ha0.etale).object.V ⟶ (Over.mk p).left => q.hom) hcond
      simp only [ObjectProperty.FullSubcategory.comp_hom] at hcondh
      apply Over.OverMorphism.ext
      refine ObjectProperty.hom_ext _ ?_
      show (j.left ≫ gLeft).hom = f.left.hom
      refine Stack.etaleAtlas_hom_ext ha0 (Over.mk p).left.property.isSheaf ?_
      simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
      rw [← hv0]
      exact calc (v.app (chartOf a0 ha0.etale)).hom ≫ j.left.hom ≫ gLeft.hom =
            ((v.app (chartOf a0 ha0.etale)).hom ≫ j.left.hom) ≫ gLeft.hom :=
          (Category.assoc _ _ _).symm
        _ = ((comparison.app (chartOf a0 ha0.etale)).hom ≫
              (v'.app (lift.functor.obj (chartOf a0 ha0.etale))).hom) ≫ gLeft.hom :=
          congrArg (· ≫ gLeft.hom) hsqw
        _ = (comparison.app (chartOf a0 ha0.etale)).hom ≫
              (t (lift.functor.obj (chartOf a0 ha0.etale))).left.hom :=
          (Category.assoc _ _ _).trans
            (congrArg ((comparison.app (chartOf a0 ha0.etale)).hom ≫ ·) hrec)
        _ = (v.app (chartOf a0 ha0.etale)).hom ≫ f.left.hom := hcondh
    refine ⟨⟨gOver, hjg⟩, ?_⟩
    apply Subtype.ext
    funext U0op
    obtain ⟨U0⟩ := U0op
    apply Subtype.ext
    apply Over.OverMorphism.ext
    show v'.app (lift.functor.obj U0) ≫ gLeft = ((s.val (Opposite.op U0)).val).left
    rw [hrecovery, htlift]
/-- For a nilpotent closed immersion of algebraic spaces, the local lifts of a morphism to a
scheme over a fixed base form a sheaf on the small étale site of scheme charts. Restriction to the functorial
étale lifts of the charts sends global lifts bijectively to sections of this sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.sheaf_of_local_lifts"]
theorem sheaf_of_local_lifts
    {B : AlgSpace.{u}} {C₀ C : Over B} {Y : Scheme.{u}}
    (p : AlgSpace.ofScheme.obj Y ⟶ B) (f : C₀ ⟶ Over.mk p) (j : C₀ ⟶ C)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.left.hom) :
    let invariance := Stack.exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj
    let lift := Classical.choose invariance
    let v := Classical.choose (Classical.choose_spec invariance)
    let v' := Classical.choose (Classical.choose_spec (Classical.choose_spec invariance))
    let comparisons := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec invariance))
    let comparison := Classical.choose comparisons
    let squares := (Classical.choose_spec comparisons).2.2.1
    let overV := Over.lift _ (v ≫ (Functor.const _).map C₀.hom)
    let overV' := Over.lift _ (v' ≫ (Functor.const _).map C.hom)
    let vOver : overV ⟶ (Functor.const _).obj C₀ :=
      { app U := Over.homMk (v.app U) rfl
        naturality _ _ i := Over.OverMorphism.ext (v.naturality i) }
    let vOver' : overV' ⟶ (Functor.const _).obj C :=
      { app U := Over.homMk (v'.app U) rfl
        naturality _ _ i := Over.OverMorphism.ext (v'.naturality i) }
    let comparisonOver : overV ⟶ lift.functor ⋙ overV' :=
      { app U := Over.homMk (comparison.app U) (by
          change comparison.app U ≫ (v'.app (lift.functor.obj U) ≫ C.hom) =
            v.app U ≫ C₀.hom
          rw [← Category.assoc, (squares U).w, Category.assoc, j.w])
        naturality _ _ i := Over.OverMorphism.ext (comparison.naturality i) }
    let localLifts := presheafOfLocalLifts (vOver ≫ (Functor.const _).map f) comparisonOver
    Presieve.IsSheaf (Stack.schemeObjectSite (Stack.ofAlgSpace C₀.left).toSchPseudofunctor)
      localLifts ∧
    Function.Bijective
      (fun f' : {g : C ⟶ Over.mk p // j ≫ g = f} =>
        (⟨fun U => ⟨vOver'.app (lift.functor.obj U.unop) ≫ f'.val, by
            apply Over.OverMorphism.ext
            change comparison.app U.unop ≫ (v'.app (lift.functor.obj U.unop) ≫ f'.val.left) =
              v.app U.unop ≫ f.left
            have restricts : j.left ≫ f'.val.left = f.left :=
              congrArg Over.Hom.left f'.property
            rw [← Category.assoc, (squares U.unop).w, Category.assoc, restricts]⟩,
          fun {U W} i => Subtype.ext (by
            change overV'.map (lift.functor.map i.unop) ≫
                (vOver'.app (lift.functor.obj U.unop) ≫ f'.val) =
              vOver'.app (lift.functor.obj W.unop) ≫ f'.val
            have commutes :
                overV'.map (lift.functor.map i.unop) ≫
                    vOver'.app (lift.functor.obj U.unop) =
                  vOver'.app (lift.functor.obj W.unop) ≫ 𝟙 C :=
              vOver'.naturality (lift.functor.map i.unop)
            exact (Category.assoc _ _ _).symm.trans
              (congrArg (fun h => h ≫ f'.val) (commutes.trans (Category.comp_id _))))⟩ :
          localLifts.sections)) := by
  exact ⟨sheaf_of_local_lifts_presheaf_is_sheaf p f j hj,
    sheaf_of_local_lifts_restriction_is_bijective p f j hj⟩

end HodgeAtoms
