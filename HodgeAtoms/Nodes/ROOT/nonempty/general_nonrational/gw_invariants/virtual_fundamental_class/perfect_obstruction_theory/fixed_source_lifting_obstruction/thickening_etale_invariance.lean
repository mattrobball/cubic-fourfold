module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.idealPullbackSheafHom_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.thickening_etale_equivalence_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.edge
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.finite_product_locally_finite_type
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api
import Hironaka.Scheme.BlowUp.InverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.algebraic_space_etale_nilpotent_thickening_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.affine_of_nilpotent_closed_immersion
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- Pullback along the source thickening of a flat square-zero lifting diagram is an
equivalence of the small étale sites of algebraic spaces. Its inverse lifts scheme and affine
charts, with the counit identifying their reductions over the original source. On a lifted
scheme chart the kernel ideal is the extension of the base ideal. Its canonical module
comparison is an isomorphism both on the lifted chart and on its reduction, and commutes
with étale restriction. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.thickening_etale_invariance"]
theorem thickeningEtaleInvariance {T T' : Scheme.{u}} (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (p : X ⟶ AlgSpace.ofScheme.obj T) (p' : X' ⟶ AlgSpace.ofScheme.obj T')
    (hSquare : IsPullback j p p' (AlgSpace.ofScheme.map i))
    (hFlat : IsRepresentableWith (HoldsViaSome @Flat)
      (show StackInGroupoids.Hom (ofAlgSpace X') (ofAlgSpace (AlgSpace.ofScheme.obj T')) from
        HodgeAtoms.Stack.ofPresheafHom p'.hom)) :
    let S := AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor
    let S' := AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor
    let v (U : S) : U.V ⟶ X :=
      ⟨homOfStrongTrans (X := U.V.obj) (Y := X.obj) U.v⟩
    let v' (U : S') : U.V ⟶ X' :=
      ⟨homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v⟩
    let compareOnReduction {D D' B B' : Scheme.{u}}
        (d : D ⟶ D') (b : B ⟶ B') (f : B ⟶ D) (f' : B' ⟶ D')
        (h : b ≫ f' = f ≫ d) (I : D'.IdealSheafData) :=
      (Scheme.Modules.pullbackComp f d).hom.app I.sheaf ≫
        (Scheme.Modules.pullbackCongr h.symm).hom.app I.sheaf ≫
        (Scheme.Modules.pullbackComp b f').inv.app I.sheaf ≫
        (Scheme.Modules.pullback b).map (I.pullbackSheafHom f')
    MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom ∧
    HasPullbacks S ∧ HasPullbacks S' ∧
    ∃ (E : S' ≌ S) (q : ∀ U : S', (E.functor.obj U).V ⟶ U.V),
      (∀ U : S', IsPullback (q U) (v (E.functor.obj U)) (v' U) j) ∧
      (∀ {U W : S'} (f : U ⟶ W),
        IsPullback (EtaleSiteHom.φ (E.functor.map f)) (q U) (q W) (EtaleSiteHom.φ f)) ∧
      PreservesLimitsOfShape WalkingCospan E.inverse ∧
      (∀ (U : S') (R : Presieve U),
        R ∈ etalePrecoverage (ofAlgSpace X').toSchPseudofunctor U ↔
          R.map E.functor ∈
            etalePrecoverage (ofAlgSpace X).toSchPseudofunctor (E.functor.obj U)) ∧
      (∀ (V : S) (U : S') (e : E.functor.obj U ≅ V),
        IsPullback (EtaleSiteHom.φ e.inv ≫ q U) (v V) (v' U) j ∧
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion ((EtaleSiteHom.φ e.inv ≫ q U).hom) ∧
        (V.V.obj.IsRepresentable → U.V.obj.IsRepresentable) ∧
        (IsAffineEtaleObject V → IsAffineEtaleObject U) ∧
        IsRepresentableWith (HoldsViaSome @Flat)
          (show StackInGroupoids.Hom (ofAlgSpace U.V) (ofAlgSpace (AlgSpace.ofScheme.obj T')) from
            HodgeAtoms.Stack.ofPresheafHom (v' U ≫ p').hom) ∧
        (∀ (W : S') (e' : E.functor.obj W ≅ V),
          ∃! a : U ≅ W, E.functor.mapIso a ≪≫ e' = e) ∧
        ∀ {A A' : Scheme.{u}}
            (b : AlgSpace.ofScheme.obj A ≅ V.V) (b' : AlgSpace.ofScheme.obj A' ≅ U.V),
          let g := AlgSpace.ofScheme.preimage (b.hom ≫ v V ≫ p)
          let g' := AlgSpace.ofScheme.preimage (b'.hom ≫ v' U ≫ p')
          let k := AlgSpace.ofScheme.preimage (b.hom ≫ EtaleSiteHom.φ e.inv ≫ q U ≫ b'.inv)
          let J := i.ker
          let K := J.comap g'
          IsPullback k g g' i ∧ Flat g' ∧
            k.ker = K ∧ K ^ 2 = 0 ∧ IsIso (J.pullbackSheafHom g') ∧
            IsIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app J.sheaf) ∧
            IsIso ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app K.sheaf) ∧
            ∀ h : k ≫ g' = g ≫ i,
              IsIso (compareOnReduction i k g g' h J) ∧
              ∀ {B' : Scheme.{u}} (r' : B' ⟶ A'), Etale r' →
                let r := pullback.snd r' k
                let k₁ := pullback.fst r' k
                let w : k₁ ≫ r' = r ≫ k := pullback.condition
                let h₁ : k₁ ≫ (r' ≫ g') = (r ≫ g) ≫ i := by
                  rw [← Category.assoc k₁, w, Category.assoc r, h, Category.assoc]
                let identify := eqToHom
                  (congrArg Scheme.IdealSheafData.sheaf (J.comap_comp r' g'))
                let restrict := K.pullbackSheafHom r'
                IsIso restrict ∧
                (Scheme.Modules.pullbackComp r' g').inv.app J.sheaf ≫
                    (Scheme.Modules.pullback r').map (J.pullbackSheafHom g') ≫ restrict =
                  J.pullbackSheafHom (r' ≫ g') ≫ identify ∧
                (Scheme.Modules.pullback r).map (compareOnReduction i k g g' h J) ≫
                    compareOnReduction k k₁ r r' w K =
                  (Scheme.Modules.pullbackComp r g).hom.app
                      ((Scheme.Modules.pullback i).obj J.sheaf) ≫
                    compareOnReduction i k₁ (r ≫ g) (r' ≫ g') h₁ J ≫
                    (Scheme.Modules.pullback k₁).map identify) := by
  have hsqz_eq :
      (fun (_ _ : Scheme.{u}) (k : _ ⟶ _) =>
        HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening k :
          MorphismProperty Scheme.{u}) =
      @TauCeti.AlgebraicGeometry.IsFirstOrderThickening.{u} :=
    MorphismProperty.ext _ _ fun _ _ k => by
      rw [HodgeAtoms.Nodes.«def».c.square_zero_thickening.isSquareZeroThickening_iff,
        TauCeti.AlgebraicGeometry.isFirstOrderThickening_iff, pow_two,
        Scheme.IdealSheafData.zero_eq_bot]
  have hsqz_bc : MorphismProperty.IsStableUnderBaseChange
      (fun (_ _ : Scheme.{u}) (k : _ ⟶ _) =>
        HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening k) := by
    rw [hsqz_eq]
    exact TauCeti.AlgebraicGeometry.IsFirstOrderThickening.isStableUnderBaseChange.{u}
  have hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom := by
    let Q : MorphismProperty Scheme.{u} := fun _ _ k =>
      HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening k
    have hQ : Q.presheaf (yoneda.map i) := by
      have := hsqz_bc
      exact MorphismProperty.relative_map (F := yoneda) hi
    have hP := IsPullback.of_hasPullback p'.hom (yoneda.map i)
    have hAS : IsAlgebraicSpace (pullback p'.hom (yoneda.map i)) :=
      isAlgebraicSpace_pullback _ _ X'.property (IsAlgebraicSpace.yoneda_obj T)
        (IsAlgebraicSpace.yoneda_obj T')
    let Pb : AlgSpace.{u} := ⟨_, hAS⟩
    let fst' : Pb ⟶ X' := ObjectProperty.homMk (pullback.fst p'.hom (yoneda.map i))
    let snd' : Pb ⟶ AlgSpace.ofScheme.obj T :=
      ObjectProperty.homMk (pullback.snd p'.hom (yoneda.map i))
    have hP' : IsPullback fst' snd' p' (AlgSpace.ofScheme.map i) :=
      IsPullback.of_map AlgSpace.toPresheaf (by ext1; exact pullback.condition) hP
    let e := hSquare.isoIsPullback _ _ hP'
    have hj' : j.hom = e.hom.hom ≫ pullback.fst p'.hom (yoneda.map i) :=
      (congrArg InducedCategory.Hom.hom (hSquare.isoIsPullback_hom_fst _ _ hP')).symm
    have hfst : Q.presheaf (pullback.fst p'.hom (yoneda.map i)) :=
      (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) Q).of_isPullback
        hP.flip hQ
    have : IsIso e.hom.hom := (AlgSpace.toPresheaf.mapIso e).isIso_hom
    have : Q.presheaf.RespectsIso := MorphismProperty.relative_respectsIso (F := yoneda) Q
    rw [hj']
    exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).mpr hfst
  have hS : HasPullbacks (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have hS' : HasPullbacks (AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have hcore := thickeningEtaleEquivalenceCore j hj
  obtain ⟨E, q, hqobj, hqarr, hcov, hcore⟩ := hcore
  refine ⟨hj, hS, hS', E, q, hqobj, hqarr, ?_, hcov, ?_⟩
  · haveI := hS
    haveI := hS'
    infer_instance
  · intro V U e
    obtain ⟨hpb, hclosed, hunique⟩ := hcore V U e
    have hchart : ∀ (A : Scheme.{u}) (b : V.V ≅ AlgSpace.ofScheme.obj A),
        ∃ (A' : Scheme.{u}) (b' : U.V ≅ AlgSpace.ofScheme.obj A'),
          IsAffine A → IsAffine A' := by
      intro A b
      have hnil := HodgeAtoms.Stack.squareZeroBaseChange_nilpotent i hi j p p' hSquare
      obtain ⟨L, v₀, v₁, c, hv₀, hv₁, hc, _, _⟩ :=
        HodgeAtoms.Stack.exists_algebraic_space_etale_nilpotent_thickening_lift j hnil
      let W : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor := ⟨V, A, b⟩
      let W' := L.functor.obj W
      have hw₀ : v₀.app W = (⟨homOfStrongTrans V.v⟩ : V.V ⟶ X) := by
        apply ObjectProperty.hom_ext
        exact hv₀ W
      have hw₁ : v₁.app W' = (⟨homOfStrongTrans W'.object.v⟩ : W'.object.V ⟶ X') := by
        apply ObjectProperty.hom_ext
        exact hv₁ W'
      have hpbW : IsPullback (c.app W) (⟨homOfStrongTrans V.v⟩ : V.V ⟶ X)
          (⟨homOfStrongTrans W'.object.v⟩ : W'.object.V ⟶ X') j := by
        have hh := hc W
        change IsPullback (c.app W) (v₀.app W) (v₁.app W') j at hh
        rw [hw₀, hw₁] at hh
        exact hh
      let d : (E.functor.obj W'.object).V ≅ V.V :=
        (hqobj W'.object).isoIsPullback _ _ hpbW
      have eW : E.functor.obj W'.object ≅ V := by
        let P := E.functor.obj W'.object
        have hv (Z : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor) :
            HodgeAtoms.Stack.ofPresheafHom (homOfStrongTrans Z.v) = Z.v := by
          letI (B : Type u) : Category (ULift.{u + 1} (Discrete B)) :=
            CategoryTheory.uliftCategory (Discrete B)
          exact HodgeAtoms.Stack.strongTrans_eq_of_modification_ofAlgSpace
            ⟨(HodgeAtoms.Stack.mapNatTransHomOfStrongTransIso Z.v).hom.as⟩
        have hd : d.hom ≫ (⟨homOfStrongTrans V.v⟩ : V.V ⟶ X) =
            (⟨homOfStrongTrans P.v⟩ : P.V ⟶ X) :=
          (hqobj W'.object).isoIsPullback_hom_snd _ _ hpbW
        have hd' : d.hom.hom ≫ homOfStrongTrans V.v = homOfStrongTrans P.v := by
          exact congrArg InducedCategory.Hom.hom hd
        have htrans : P.v = (HodgeAtoms.Stack.ofPresheafHom d.hom.hom).vcomp V.v := by
          rw [← hv P, ← hv V]
          change HodgeAtoms.Stack.ofPresheafHom (homOfStrongTrans P.v) =
            (HodgeAtoms.Stack.ofPresheafHom d.hom.hom).vcomp
              (HodgeAtoms.Stack.ofPresheafHom (homOfStrongTrans V.v))
          rw [← HodgeAtoms.Stack.ofPresheafHom_comp_algSpace, hd']
        let f : P ⟶ V := ⟨d.hom, eqToIso htrans⟩
        haveI : IsIso f.φ := d.isIso_hom
        haveI : IsIso f := HodgeAtoms.Stack.etaleSiteHom_isIso_of_underlying_isIso f
        exact asIso f
      let eU : W'.object ≅ U := E.functor.preimageIso (eW ≪≫ e.symm)
      let eUV : U.V ≅ W'.object.V :=
        ⟨eU.inv.φ, eU.hom.φ, by
          have hh := congrArg EtaleSiteHom.φ eU.inv_hom_id
          exact hh, by
          have hh := congrArg EtaleSiteHom.φ eU.hom_inv_id
          exact hh⟩
      refine ⟨W'.U, eUV ≪≫ W'.chart, ?_⟩
      intro hA
      let gg : A ⟶ T := AlgSpace.ofScheme.preimage
        (b.inv ≫ (⟨homOfStrongTrans V.v⟩ : V.V ⟶ X) ≫ p)
      let gg' : W'.U ⟶ T' := AlgSpace.ofScheme.preimage
        (W'.chart.inv ≫ (⟨homOfStrongTrans W'.object.v⟩ : W'.object.V ⟶ X') ≫ p')
      let kk : A ⟶ W'.U := AlgSpace.ofScheme.preimage
        (b.inv ≫ c.app W ≫ W'.chart.hom)
      have hpbAlg : IsPullback (b.inv ≫ c.app W ≫ W'.chart.hom)
          (b.inv ≫ (⟨homOfStrongTrans V.v⟩ : V.V ⟶ X) ≫ p)
          (W'.chart.inv ≫ (⟨homOfStrongTrans W'.object.v⟩ : W'.object.V ⟶ X') ≫ p')
          (AlgSpace.ofScheme.map i) := by
        have h1 := hpbW.paste_vert hSquare
        refine h1.of_iso b W'.chart (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;>
          simp [Category.assoc]
      have hsq : IsPullback kk gg gg' i := by
        have h1 : IsPullback (AlgSpace.ofScheme.map kk) (AlgSpace.ofScheme.map gg)
            (AlgSpace.ofScheme.map gg') (AlgSpace.ofScheme.map i) := by
          simpa [gg, gg', kk] using hpbAlg
        refine IsPullback.of_map AlgSpace.ofScheme ?_ h1
        apply AlgSpace.ofScheme.map_injective
        rw [AlgSpace.ofScheme.map_comp, AlgSpace.ofScheme.map_comp]
        exact h1.w
      have hk : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening kk :=
        hsqz_bc.of_isPullback hsq.flip hi
      letI : IsAffine A := hA
      letI : AlgebraicGeometry.IsClosedImmersion kk := hk.1
      exact HodgeAtoms.affine_of_nilpotent_closed_immersion kk ⟨2, hk.2⟩
    have hrepr : V.V.obj.IsRepresentable → U.V.obj.IsRepresentable := by
      intro hr
      letI := hr
      obtain ⟨A, ⟨r⟩⟩ := Functor.IsRepresentable.has_representation (F := V.V.obj)
      let b : V.V ≅ AlgSpace.ofScheme.obj A := ObjectProperty.isoMk _ r.toIso.symm
      obtain ⟨A', b', _⟩ := hchart A b
      exact Functor.IsRepresentable.mk' (AlgSpace.toPresheaf.mapIso b'.symm)
    have haffine : IsAffineEtaleObject V → IsAffineEtaleObject U := by
      intro ha
      obtain ⟨A, hA, ⟨b⟩⟩ := (isAffineEtaleObject_iff V).mp ha
      obtain ⟨A', b', hA'⟩ := hchart A b
      exact (isAffineEtaleObject_iff U).mpr ⟨A', hA' hA, ⟨b'⟩⟩
    have hvU : HodgeAtoms.Stack.ofPresheafHom (homOfStrongTrans U.v) = U.v := by
      letI (A : Type u) : Category (ULift.{u + 1} (Discrete A)) := CategoryTheory.uliftCategory (Discrete A)
      exact HodgeAtoms.Stack.strongTrans_eq_of_modification_ofAlgSpace
        ⟨(HodgeAtoms.Stack.mapNatTransHomOfStrongTransIso U.v).hom.as⟩
    have hflatU : IsRepresentableWith (HoldsViaSome @Flat)
        (show StackInGroupoids.Hom (ofAlgSpace U.V) (ofAlgSpace (AlgSpace.ofScheme.obj T')) from
          HodgeAtoms.Stack.ofPresheafHom ((⟨homOfStrongTrans U.v⟩ : U.V ⟶ X') ≫ p').hom) := by
      change IsRepresentableWith (HoldsViaSome @Flat)
        (HodgeAtoms.Stack.ofPresheafHom (homOfStrongTrans U.v ≫ p'.hom))
      rw [HodgeAtoms.Stack.ofPresheafHom_comp_algSpace, hvU]
      exact compositionRepresentable_of_comp (P₁ := @Etale) (P₂ := @Flat) (P₃ := @Flat)
        (by intro A B C k l hk hl; haveI := hk; haveI := hl; infer_instance)
        U.v _ U.isEtale hFlat
    refine ⟨hpb, hclosed, hrepr, haffine, hflatU, hunique, ?_⟩
    intro A A' b b'
    set vV : V.V ⟶ X := ⟨homOfStrongTrans (X := V.V.obj) (Y := X.obj) V.v⟩ with hvV
    set vU : U.V ⟶ X' := ⟨homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v⟩ with hvU
    set gg : A ⟶ T := AlgSpace.ofScheme.preimage (b.hom ≫ vV ≫ p) with hgg
    set gg' : A' ⟶ T' := AlgSpace.ofScheme.preimage (b'.hom ≫ vU ≫ p') with hgg'
    set kk : A ⟶ A' :=
      AlgSpace.ofScheme.preimage (b.hom ≫ EtaleSiteHom.φ e.inv ≫ q U ≫ b'.inv) with hkk
    have hpbAlg : IsPullback (b.hom ≫ EtaleSiteHom.φ e.inv ≫ q U ≫ b'.inv)
        (b.hom ≫ vV ≫ p) (b'.hom ≫ vU ≫ p') (AlgSpace.ofScheme.map i) := by
      have h1 := hpb.paste_vert hSquare
      refine h1.of_iso b.symm b'.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;>
        simp [Category.assoc, hvV, hvU]
    have hsq : IsPullback kk gg gg' i := by
      have h1 : IsPullback (AlgSpace.ofScheme.map kk) (AlgSpace.ofScheme.map gg)
          (AlgSpace.ofScheme.map gg') (AlgSpace.ofScheme.map i) := by
        simpa [hgg, hgg', hkk] using hpbAlg
      refine IsPullback.of_map AlgSpace.ofScheme ?_ h1
      apply AlgSpace.ofScheme.map_injective
      rw [AlgSpace.ofScheme.map_comp, AlgSpace.ofScheme.map_comp]
      exact h1.w
    have hflatgg' : Flat gg' := by
      have hsome : HoldsViaSome @Flat (vU.hom ≫ p'.hom) := by
        have hp := HodgeAtoms.Stack.holdsViaSome_homOfStrongTrans
          (HodgeAtoms.Stack.ofPresheafHom (vU ≫ p').hom) hflatU
        have heq : homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom (vU ≫ p').hom) =
            vU.hom ≫ p'.hom := by
          ext b y
          have hpoint : Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := U.V.obj) b ⟨⟨y⟩⟩ = y :=
            (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := U.V.obj) b).apply_symm_apply y
          have h₁ := HodgeAtoms.Stack.homOfStrongTrans_app
            (HodgeAtoms.Stack.ofPresheafHom (vU ≫ p').hom) b y
          have h₂ := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj.{u + 1}
            (vU ≫ p').hom ⟨⟨y⟩⟩
          rw [hpoint] at h₂
          exact h₁.trans h₂
        exact heq ▸ hp
      have hiso : IsIso (b'.hom.hom : yoneda.obj A' ⟶ U.V.obj) :=
        (AlgSpace.toPresheaf.mapIso b').isIso_hom
      have hatlas : EtaleAtlas (b'.hom.hom : yoneda.obj A' ⟶ U.V.obj) :=
        @EtaleAtlas.of_isIso _ _ _ hiso
      have hflat : Flat (yoneda.preimage (b'.hom.hom ≫ (vU.hom ≫ p'.hom))) :=
        (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl))) U.V.property
          (vU.hom ≫ p'.hom)).mp hsome ⟨A', b'.hom.hom, hatlas⟩
      have hmap : (b'.hom.hom ≫ (vU.hom ≫ p'.hom) : yoneda.obj A' ⟶ yoneda.obj T') =
          yoneda.map gg' := by
        have h2 : AlgSpace.ofScheme.map gg' = b'.hom ≫ vU ≫ p' := by
          rw [hgg', Functor.map_preimage]
        rw [← AlgSpace.ofScheme_map_hom gg', h2]
        ext b y
        rfl
      exact yoneda.preimage_map gg' ▸ (hmap ▸ hflat)
    have hker : kk.ker = i.ker.comap gg' := by
      haveI : IsClosedImmersion i := hi.1
      have hcan := IsPullback.of_hasPullback gg' i
      have hf : (hsq.isoIsPullback _ _ hcan).hom ≫ pullback.fst gg' i = kk :=
        hsq.isoIsPullback_hom_fst _ _ hcan
      rw [← hf, Scheme.Hom.ker_comp_of_isIso,
        Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    have hkksq : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening kk :=
      hsqz_bc.of_isPullback hsq.flip hi
    have hKsq : (i.ker.comap gg') ^ 2 = 0 := by
      rw [← hker]
      exact hkksq.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show IsPullback kk gg gg' i
      exact hsq
    · show Flat gg'
      exact hflatgg'
    · show kk.ker = i.ker.comap gg'
      exact hker
    · show (i.ker.comap gg') ^ 2 = 0
      exact hKsq
    · show IsIso (i.ker.pullbackSheafHom gg')
      haveI := hflatgg'
      infer_instance
    · show IsIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app i.ker.sheaf)
      exact HodgeAtoms.Stack.squareZero_unit_isIso i hi i.ker rfl
    · show IsIso ((Scheme.Modules.pullbackPushforwardAdjunction kk).unit.app
        (i.ker.comap gg').sheaf)
      exact HodgeAtoms.Stack.squareZero_unit_isIso kk hkksq _ hker
    · intro h
      refine ⟨?_, ?_⟩
      · haveI := hflatgg'
        infer_instance
      · intro B' r' hr'
        refine ⟨?_, ?_, ?_⟩
        · show IsIso ((i.ker.comap gg').pullbackSheafHom r')
          haveI : Etale r' := hr'
          infer_instance
        · show (Scheme.Modules.pullbackComp r' gg').inv.app i.ker.sheaf ≫
              (Scheme.Modules.pullback r').map (i.ker.pullbackSheafHom gg') ≫
                (i.ker.comap gg').pullbackSheafHom r' =
            i.ker.pullbackSheafHom (r' ≫ gg') ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf (i.ker.comap_comp r' gg'))
          exact idealPullbackSheafHom_comp i.ker gg' r'
        · show (Scheme.Modules.pullback (pullback.snd r' kk)).map
              ((Scheme.Modules.pullbackComp gg i).hom.app i.ker.sheaf ≫
                (Scheme.Modules.pullbackCongr h.symm).hom.app i.ker.sheaf ≫
                (Scheme.Modules.pullbackComp kk gg').inv.app i.ker.sheaf ≫
                (Scheme.Modules.pullback kk).map (i.ker.pullbackSheafHom gg')) ≫
              ((Scheme.Modules.pullbackComp (pullback.snd r' kk) kk).hom.app
                  (i.ker.comap gg').sheaf ≫
                (Scheme.Modules.pullbackCongr pullback.condition.symm).hom.app
                  (i.ker.comap gg').sheaf ≫
                (Scheme.Modules.pullbackComp (pullback.fst r' kk) r').inv.app
                  (i.ker.comap gg').sheaf ≫
                (Scheme.Modules.pullback (pullback.fst r' kk)).map
                  ((i.ker.comap gg').pullbackSheafHom r')) =
            (Scheme.Modules.pullbackComp (pullback.snd r' kk) gg).hom.app
                ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≫
              ((Scheme.Modules.pullbackComp (pullback.snd r' kk ≫ gg) i).hom.app i.ker.sheaf ≫
                (Scheme.Modules.pullbackCongr
                  (by rw [← Category.assoc, pullback.condition, Category.assoc, h,
                    Category.assoc] :
                    pullback.fst r' kk ≫ (r' ≫ gg') =
                      (pullback.snd r' kk ≫ gg) ≫ i).symm).hom.app i.ker.sheaf ≫
                (Scheme.Modules.pullbackComp (pullback.fst r' kk) (r' ≫ gg')).inv.app
                  i.ker.sheaf ≫
                (Scheme.Modules.pullback (pullback.fst r' kk)).map
                  (i.ker.pullbackSheafHom (r' ≫ gg'))) ≫
              (Scheme.Modules.pullback (pullback.fst r' kk)).map
                (eqToHom (congrArg Scheme.IdealSheafData.sheaf (i.ker.comap_comp r' gg')))
          let d : (Scheme.Modules.pullback r').obj (i.ker.comap gg').sheaf ⟶
              (i.ker.comap (r' ≫ gg')).sheaf :=
            (i.ker.comap gg').pullbackSheafHom r' ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf (i.ker.comap_comp r' gg').symm)
          have hiota {M N : B'.IdealSheafData} (e : M = N) :
              eqToHom (congrArg Scheme.IdealSheafData.sheaf e) ≫ N.sheafι = M.sheafι := by
            cases e
            exact Category.id_comp _
          set_option backward.isDefEq.respectTransparency false in
          have hd : ∀ (O : A'.Opens) (z : Γ((i.ker.comap gg').sheaf, O)),
              (i.ker.comap (r' ≫ gg')).sheafι.app (r' ⁻¹ᵁ O)
                (d.app _ (r'.pullbackSections _ O z)) =
                  r'.app O ((i.ker.comap gg').sheafι.app O z) := by
            intro O z
            have hcomp :
                (((i.ker.comap gg').pullbackSheafHom r' ≫
                  eqToHom (congrArg Scheme.IdealSheafData.sheaf (i.ker.comap_comp r' gg').symm)) ≫
                    (i.ker.comap (r' ≫ gg')).sheafι) =
                  (i.ker.comap gg').pullbackSheafHom r' ≫
                    ((i.ker.comap gg').comap r').sheafι :=
              (Category.assoc _ _ _).trans
                (congrArg ((i.ker.comap gg').pullbackSheafHom r' ≫ ·)
                  (hiota (i.ker.comap_comp r' gg').symm))
            have ht := congrArg
              (fun f : (Scheme.Modules.pullback r').obj (i.ker.comap gg').sheaf ⟶ _ =>
                f.app (r' ⁻¹ᵁ O) (r'.pullbackSections _ O z)) hcomp
            refine ht.trans ?_
            rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
              Scheme.Hom.pullbackSections_apply,
              Scheme.IdealSheafData.pullbackSheafHom_app_unit_app,
              Scheme.IdealSheafData.sheafι_app_sectionMk]
          have hpaste := HodgeAtoms.Stack.chartIdeal_paste i gg gg' kk h.symm
            (pullback.snd r' kk) r' (pullback.fst r' kk) pullback.condition.symm
            (show (pullback.snd r' kk ≫ gg) ≫ i =
                pullback.fst r' kk ≫ r' ≫ gg' from by
              symm
              rw [← Category.assoc, pullback.condition, Category.assoc, h, Category.assoc])
            i.ker d hd
          have hpaste' := congrArg
            (fun f => f ≫ (Scheme.Modules.pullback (pullback.fst r' kk)).map
              (eqToHom (congrArg Scheme.IdealSheafData.sheaf (i.ker.comap_comp r' gg')))) hpaste
          have hc :
              eqToHom (congrArg Scheme.IdealSheafData.sheaf (i.ker.comap_comp r' gg').symm) ≫
                eqToHom (congrArg Scheme.IdealSheafData.sheaf (i.ker.comap_comp r' gg')) =
                  𝟙 (((i.ker.comap gg').comap r').sheaf) := by
            rw [eqToHom_trans]
            exact eqToHom_refl _ _
          simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Functor.map_comp,
            Category.assoc, d] at hpaste'
          simp only [← Functor.map_comp, hc, Functor.map_id, Category.comp_id] at hpaste'
          simpa only [Functor.map_comp, Category.assoc] using hpaste'.symm

end HodgeAtoms
