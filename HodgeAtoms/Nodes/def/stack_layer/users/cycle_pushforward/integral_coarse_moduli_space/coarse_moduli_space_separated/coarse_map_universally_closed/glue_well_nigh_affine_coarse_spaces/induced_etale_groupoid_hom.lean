module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.OverPullbackLeft
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.StabilizerBaseChangeMorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.groupoid_scheme_of_affine_scheme_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_groupoid_hom_arrow_pullback_package
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_groupoid_hom_representation

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Relation groupoids of a well-nigh affine chart and of its 2-cartesian pullback along a
stabilizer-preserving morphism, together with the induced morphism of groupoid schemes
(Stacks Project, Tags 0DUS, 0DUQ, and 0DU9). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_groupoid_hom"]
theorem wellNighAffine_coarseInduced_etale_groupoidHom
    (W' W : StackInGroupoids.{u})
    (V P : Scheme.{u}) (hV : IsAffine V) (hP : IsAffine P)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (vP : StackInGroupoids.Hom (schemeStack P) W')
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hvP : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
      ∃ (R : SpaceRep vP t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (g : StackInGroupoids.Hom W' W)
    (gP : P ⟶ V)
    (hgP : Etale gP)
    (hg_stab : IsStabilizerPreserving g)
    (hcart : ∃ (R : SpaceRep g v) (e : yoneda.obj P ≅ R.space),
      e.hom ≫ R.toBase = yoneda.map gP ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom e.hom).vcomp
          (R.bicategoricalEquivalence.hom.vcomp
            (TauCeti.Stack.twoFiberProduct.fst g v)))
        vP))
    (hsquare : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vP.vcomp g)
      ((ofPresheafHom (yoneda.map gP)).vcomp v))) :
    ∃ (Bs : Scheme.{u}) (G G' : Stacks.Groupoids.GroupoidScheme Bs) (F : G'.Hom G)
      (eU : G.objects.left ≅ V) (eP : G'.objects.left ≅ P),
      IsAffine G.objects.left ∧ IsAffine G.arrows.left ∧
      IsAffine G'.objects.left ∧ IsAffine G'.arrows.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G.source.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G.target.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G'.source.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G'.target.left ∧
      Etale F.mapObjects.left ∧
      IsPullback F.mapArrows.left G'.source.left G.source.left F.mapObjects.left ∧
      IsPullback F.mapArrows.left G'.target.left G.target.left F.mapObjects.left ∧
      IsPullback (Stacks.AlgebraicGeometry.stabilizerMap F).left
        (Stacks.AlgebraicGeometry.stabilizer G').hom (Stacks.AlgebraicGeometry.stabilizer G).hom
        F.mapObjects.left ∧
      F.mapObjects.left = eP.hom ≫ gP ≫ eU.inv ∧
      (∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ V),
        (∃ warr : T ⟶ G.arrows.left,
          warr ≫ G.source.left = u₁ ≫ eU.inv ∧ warr ≫ G.target.left = u₂ ≫ eU.inv) ↔
        Nonempty
          ((((ofPresheafHom (yoneda.map u₁)).vcomp v).app ⟨op T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((ofPresheafHom (yoneda.map u₂)).vcomp v).app ⟨op T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 T))))) ∧
      (∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
        (∃ warr : T ⟶ G'.arrows.left,
          warr ≫ G'.source.left = u₁ ≫ eP.inv ∧ warr ≫ G'.target.left = u₂ ≫ eP.inv) ↔
        Nonempty
          ((((ofPresheafHom (yoneda.map u₁)).vcomp vP).app ⟨op T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((ofPresheafHom (yoneda.map u₂)).vcomp vP).app ⟨op T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 T))))) := by
  classical
  have hcancel : ∀ {X Y : Scheme.{u}} (h : X = Y), eqToHom h.symm ≫ eqToHom h = 𝟙 Y := by
    intro X Y h
    simp
  have hcancel' : ∀ {X Y : Scheme.{u}} (h : X = Y), eqToHom h ≫ eqToHom h.symm = 𝟙 X := by
    intro X Y h
    simp
  have hmid : ∀ {X Y Z W : Scheme.{u}} (h : X = Y) (f : Z ⟶ Y) (g : Y ⟶ W),
      f ≫ eqToHom h.symm ≫ eqToHom h ≫ g = f ≫ g := by
    intro X Y Z W h f g
    rw [← Category.assoc (eqToHom h.symm) (eqToHom h) g, hcancel, Category.id_comp]
  have hmid' : ∀ {X Y Z W : Scheme.{u}} (h : X = Y) (f : Z ⟶ X) (g : X ⟶ W),
      f ≫ eqToHom h ≫ eqToHom h.symm ≫ g = f ≫ g := by
    intro X Y Z W h f g
    rw [← Category.assoc (eqToHom h) (eqToHom h.symm) g, hcancel', Category.id_comp]
  have hcc : ∀ {X Y Z : Scheme.{u}} (h : X = Y) (f : Z ⟶ Y),
      f ≫ eqToHom h.symm ≫ eqToHom h = f := by
    intro X Y Z h f
    rw [hcancel, Category.comp_id]
  have hcc' : ∀ {X Y Z : Scheme.{u}} (h : X = Y) (f : Z ⟶ X),
      f ≫ eqToHom h ≫ eqToHom h.symm = f := by
    intro X Y Z h f
    rw [hcancel', Category.comp_id]
  -- Relation groupoid data for `v`.
  obtain ⟨Rrep, S, ε, tS, htS0, htFin, htFlat, htLfp, htSurj⟩ := hv V v
  let sS : S ⟶ V := yoneda.preimage (ε.hom ≫ Rrep.toSource)
  have hsS0 : ε.hom ≫ Rrep.toSource = yoneda.map sS := by simp [sS]
  obtain ⟨GA, hGs, hGt, hinv2, hmatchS⟩ :=
    wellNighAffine_groupoid_laws W V v Rrep S ε sS tS hsS0 htS0
  have hsS : ε.hom ≫ Rrep.toSource = yoneda.map GA.source := by rw [hGs]; exact hsS0
  have htS : ε.hom ≫ Rrep.toBase = yoneda.map GA.target := by rw [hGt]; exact htS0
  have htGAfin : IsFinite GA.target := by rw [hGt]; exact htFin
  have htGAflat : Flat GA.target := by rw [hGt]; exact htFlat
  have htGAlfp : LocallyOfFinitePresentation GA.target := by rw [hGt]; exact htLfp
  have hsGAfin : IsFinite GA.source := by
    have hit : GA.inverse ≫ GA.target = GA.source := GA.inverse_target
    haveI : IsIso GA.inverse := ⟨⟨GA.inverse, hinv2, hinv2⟩⟩
    haveI : IsFinite GA.target := htGAfin
    rw [← hit]
    exact inferInstance
  have hsGAflat : Flat GA.source := by
    have hit : GA.inverse ≫ GA.target = GA.source := GA.inverse_target
    haveI : IsIso GA.inverse := ⟨⟨GA.inverse, hinv2, hinv2⟩⟩
    haveI : Flat GA.target := htGAflat
    rw [← hit]
    exact inferInstance
  have hsGAlfp : LocallyOfFinitePresentation GA.source := by
    have hit : GA.inverse ≫ GA.target = GA.source := GA.inverse_target
    haveI : IsIso GA.inverse := ⟨⟨GA.inverse, hinv2, hinv2⟩⟩
    haveI : LocallyOfFinitePresentation GA.target := htGAlfp
    rw [← hit]
    exact inferInstance
  have hSaff : IsAffine S := by
    haveI : IsAffine V := hV
    haveI : IsFinite tS := htFin
    exact isAffine_of_isAffineHom tS
  -- Relation groupoid data for `vP`.
  obtain ⟨RrepP, SP, εP, tSP, htSP0, htPFin, htPFlat, htPLfp, htPSurj⟩ := hvP P vP
  let sSP : SP ⟶ P := yoneda.preimage (εP.hom ≫ RrepP.toSource)
  have hsSP0 : εP.hom ≫ RrepP.toSource = yoneda.map sSP := by simp [sSP]
  obtain ⟨GP, hGsP, hGtP, hinv2P, hmatchP⟩ :=
    wellNighAffine_groupoid_laws W' P vP RrepP SP εP sSP tSP hsSP0 htSP0
  have hsSP : εP.hom ≫ RrepP.toSource = yoneda.map GP.source := by rw [hGsP]; exact hsSP0
  have htSP : εP.hom ≫ RrepP.toBase = yoneda.map GP.target := by rw [hGtP]; exact htSP0
  have htGPfin : IsFinite GP.target := by rw [hGtP]; exact htPFin
  have htGPflat : Flat GP.target := by rw [hGtP]; exact htPFlat
  have htGPlfp : LocallyOfFinitePresentation GP.target := by rw [hGtP]; exact htPLfp
  have hsGPfin : IsFinite GP.source := by
    have hit : GP.inverse ≫ GP.target = GP.source := GP.inverse_target
    haveI : IsIso GP.inverse := ⟨⟨GP.inverse, hinv2P, hinv2P⟩⟩
    haveI : IsFinite GP.target := htGPfin
    rw [← hit]
    exact inferInstance
  have hsGPflat : Flat GP.source := by
    have hit : GP.inverse ≫ GP.target = GP.source := GP.inverse_target
    haveI : IsIso GP.inverse := ⟨⟨GP.inverse, hinv2P, hinv2P⟩⟩
    haveI : Flat GP.target := htGPflat
    rw [← hit]
    exact inferInstance
  have hsGPlfp : LocallyOfFinitePresentation GP.source := by
    have hit : GP.inverse ≫ GP.target = GP.source := GP.inverse_target
    haveI : IsIso GP.inverse := ⟨⟨GP.inverse, hinv2P, hinv2P⟩⟩
    haveI : LocallyOfFinitePresentation GP.target := htGPlfp
    rw [← hit]
    exact inferInstance
  have hSPaff : IsAffine SP := by
    haveI : IsAffine P := hP
    haveI : IsFinite tSP := htPFin
    exact isAffine_of_isAffineHom tSP
  haveI : IsAffine V := hV
  haveI : IsAffine P := hP
  haveI : IsAffine S := hSaff
  haveI : IsAffine SP := hSPaff
  -- The induced map on arrow schemes and its cartesian squares.
  obtain ⟨ψ, hψs, hψt, hψunit, hψinv, hψcomp, hψsrcPb, hψtgtPb, hψcrit⟩ :=
    wellNighAffine_coarseInduced_etale_groupoidHom_arrowPullbackPackage W' W V P v vP g gP
      hg_stab hcart hsquare S SP Rrep ε GA hsS htS hmatchS RrepP εP GP hsSP htSP hmatchP
  -- Transport both affine groupoids to groupoid schemes over the terminal base.
  obtain ⟨G, ho, ha, hsG, htG, hunitG, -, hcompG, -⟩ :=
    groupoidSchemeOfAffineSchemeGroupoid V S GA hsGAfin hsGAflat hsGAlfp htGAfin htGAflat htGAlfp
  obtain ⟨G', ho', ha', hsG', htG', hunitG', -, hcompG', -⟩ :=
    groupoidSchemeOfAffineSchemeGroupoid P SP GP hsGPfin hsGPflat hsGPlfp htGPfin htGPflat htGPlfp
  have hsrcG : G.source.left = eqToHom ha ≫ GA.source ≫ eqToHom ho.symm := by
    calc G.source.left = (G.source.left ≫ eqToHom ho) ≫ eqToHom ho.symm := by
          rw [Category.assoc, hcancel, Category.comp_id]
      _ = eqToHom ha ≫ GA.source ≫ eqToHom ho.symm := by rw [hsG, Category.assoc]
  have htgtG : G.target.left = eqToHom ha ≫ GA.target ≫ eqToHom ho.symm := by
    calc G.target.left = (G.target.left ≫ eqToHom ho) ≫ eqToHom ho.symm := by
          rw [Category.assoc, hcancel, Category.comp_id]
      _ = eqToHom ha ≫ GA.target ≫ eqToHom ho.symm := by rw [htG, Category.assoc]
  have hsrcG' : G'.source.left = eqToHom ha' ≫ GP.source ≫ eqToHom ho'.symm := by
    calc G'.source.left = (G'.source.left ≫ eqToHom ho') ≫ eqToHom ho'.symm := by
          rw [Category.assoc, hcancel, Category.comp_id]
      _ = eqToHom ha' ≫ GP.source ≫ eqToHom ho'.symm := by rw [hsG', Category.assoc]
  have htgtG' : G'.target.left = eqToHom ha' ≫ GP.target ≫ eqToHom ho'.symm := by
    calc G'.target.left = (G'.target.left ≫ eqToHom ho') ≫ eqToHom ho'.symm := by
          rw [Category.assoc, hcancel, Category.comp_id]
      _ = eqToHom ha' ≫ GP.target ≫ eqToHom ho'.symm := by rw [htG', Category.assoc]
  have hunitGform : G.identity.left = eqToHom ho ≫ GA.unit ≫ eqToHom ha.symm := by
    calc G.identity.left = (G.identity.left ≫ eqToHom ha) ≫ eqToHom ha.symm := by
          rw [Category.assoc, hcancel, Category.comp_id]
      _ = eqToHom ho ≫ GA.unit ≫ eqToHom ha.symm := by rw [← hunitG, Category.assoc]
  have hunitG'form : G'.identity.left = eqToHom ho' ≫ GP.unit ≫ eqToHom ha'.symm := by
    calc G'.identity.left = (G'.identity.left ≫ eqToHom ha') ≫ eqToHom ha'.symm := by
          rw [Category.assoc, hcancel, Category.comp_id]
      _ = eqToHom ho' ≫ GP.unit ≫ eqToHom ha'.symm := by rw [← hunitG', Category.assoc]
  let mo : G'.objects.left ⟶ G.objects.left := eqToHom ho' ≫ gP ≫ eqToHom ho.symm
  let ma : G'.arrows.left ⟶ G.arrows.left := eqToHom ha' ≫ ψ ≫ eqToHom ha.symm
  have hmo : mo = eqToHom ho' ≫ gP ≫ eqToHom ho.symm := rfl
  have hma : ma = eqToHom ha' ≫ ψ ≫ eqToHom ha.symm := rfl
  -- Key computation for composition in the transported groupoid schemes.
  have keyG : ∀ {T : Over (CategoryTheory.Limits.terminal Scheme.{u})}
      (a b : T ⟶ G.arrows) (w : a ≫ G.source = b ≫ G.target),
      ((CategoryTheory.Limits.pullback.lift a b w).left ≫ G.comp.left) ≫ eqToHom ha =
        CategoryTheory.Limits.pullback.lift (b.left ≫ eqToHom ha) (a.left ≫ eqToHom ha)
          (by
            have hw : b.left ≫ G.target.left = a.left ≫ G.source.left := by
              have hh := congrArg CategoryTheory.Over.Hom.left w
              simpa only [CategoryTheory.Over.comp_left] using hh.symm
            simpa only [Category.assoc, htG, hsG] using congrArg (· ≫ eqToHom ho) hw) ≫
          GA.composition := by
    intro T a b w
    have hw : b.left ≫ G.target.left = a.left ≫ G.source.left := by
      have hh := congrArg CategoryTheory.Over.Hom.left w
      simpa only [CategoryTheory.Over.comp_left] using hh.symm
    have hfst : (CategoryTheory.Limits.pullback.lift a b w).left ≫
        (CategoryTheory.Limits.pullback.fst G.source G.target).left = a.left := by
      have h := congrArg CategoryTheory.Over.Hom.left
        (CategoryTheory.Limits.pullback.lift_fst a b w)
      simpa only [CategoryTheory.Over.comp_left] using h
    have hsnd : (CategoryTheory.Limits.pullback.lift a b w).left ≫
        (CategoryTheory.Limits.pullback.snd G.source G.target).left = b.left := by
      have h := congrArg CategoryTheory.Over.Hom.left
        (CategoryTheory.Limits.pullback.lift_snd a b w)
      simpa only [CategoryTheory.Over.comp_left] using h
    have hlift : (CategoryTheory.Limits.pullback.lift a b w).left ≫
        (Stacks.AlgebraicGeometry.overPullbackLeftIso G.source G.target).hom =
        CategoryTheory.Limits.pullback.lift a.left b.left (by
          have hh := congrArg CategoryTheory.Over.Hom.left w
          simpa only [CategoryTheory.Over.comp_left] using hh) := by
      apply CategoryTheory.Limits.pullback.hom_ext
      · rw [Category.assoc, Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_fst, hfst]
        exact (CategoryTheory.Limits.pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_snd, hsnd]
        exact (CategoryTheory.Limits.pullback.lift_snd _ _ _).symm
    rw [Category.assoc, hcompG, ← Category.assoc, hlift, ← Category.assoc]
    congr 1
    apply CategoryTheory.Limits.pullback.hom_ext
    · rw [Category.assoc, CategoryTheory.Limits.pullback.lift_fst,
        ← Category.assoc _ (CategoryTheory.Limits.pullback.snd _ _) (eqToHom ha),
        CategoryTheory.Limits.pullback.lift_snd, CategoryTheory.Limits.pullback.lift_fst]
    · rw [Category.assoc, CategoryTheory.Limits.pullback.lift_snd,
        ← Category.assoc _ (CategoryTheory.Limits.pullback.fst _ _) (eqToHom ha),
        CategoryTheory.Limits.pullback.lift_fst, CategoryTheory.Limits.pullback.lift_snd]
  have keyG' : ∀ {T : Over (CategoryTheory.Limits.terminal Scheme.{u})}
      (a b : T ⟶ G'.arrows) (w : a ≫ G'.source = b ≫ G'.target),
      ((CategoryTheory.Limits.pullback.lift a b w).left ≫ G'.comp.left) ≫ eqToHom ha' =
        CategoryTheory.Limits.pullback.lift (b.left ≫ eqToHom ha') (a.left ≫ eqToHom ha')
          (by
            have hw : b.left ≫ G'.target.left = a.left ≫ G'.source.left := by
              have hh := congrArg CategoryTheory.Over.Hom.left w
              simpa only [CategoryTheory.Over.comp_left] using hh.symm
            simpa only [Category.assoc, htG', hsG'] using congrArg (· ≫ eqToHom ho') hw) ≫
          GP.composition := by
    intro T a b w
    have hw : b.left ≫ G'.target.left = a.left ≫ G'.source.left := by
      have hh := congrArg CategoryTheory.Over.Hom.left w
      simpa only [CategoryTheory.Over.comp_left] using hh.symm
    have hfst : (CategoryTheory.Limits.pullback.lift a b w).left ≫
        (CategoryTheory.Limits.pullback.fst G'.source G'.target).left = a.left := by
      have h := congrArg CategoryTheory.Over.Hom.left
        (CategoryTheory.Limits.pullback.lift_fst a b w)
      simpa only [CategoryTheory.Over.comp_left] using h
    have hsnd : (CategoryTheory.Limits.pullback.lift a b w).left ≫
        (CategoryTheory.Limits.pullback.snd G'.source G'.target).left = b.left := by
      have h := congrArg CategoryTheory.Over.Hom.left
        (CategoryTheory.Limits.pullback.lift_snd a b w)
      simpa only [CategoryTheory.Over.comp_left] using h
    have hlift : (CategoryTheory.Limits.pullback.lift a b w).left ≫
        (Stacks.AlgebraicGeometry.overPullbackLeftIso G'.source G'.target).hom =
        CategoryTheory.Limits.pullback.lift a.left b.left (by
          have hh := congrArg CategoryTheory.Over.Hom.left w
          simpa only [CategoryTheory.Over.comp_left] using hh) := by
      apply CategoryTheory.Limits.pullback.hom_ext
      · rw [Category.assoc, Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_fst, hfst]
        exact (CategoryTheory.Limits.pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_snd, hsnd]
        exact (CategoryTheory.Limits.pullback.lift_snd _ _ _).symm
    rw [Category.assoc, hcompG', ← Category.assoc, hlift, ← Category.assoc]
    congr 1
    apply CategoryTheory.Limits.pullback.hom_ext
    · rw [Category.assoc, CategoryTheory.Limits.pullback.lift_fst,
        ← Category.assoc _ (CategoryTheory.Limits.pullback.snd _ _) (eqToHom ha'),
        CategoryTheory.Limits.pullback.lift_snd, CategoryTheory.Limits.pullback.lift_fst]
    · rw [Category.assoc, CategoryTheory.Limits.pullback.lift_snd,
        ← Category.assoc _ (CategoryTheory.Limits.pullback.fst _ _) (eqToHom ha'),
        CategoryTheory.Limits.pullback.lift_fst, CategoryTheory.Limits.pullback.lift_snd]
  -- The morphism of groupoid schemes.
  let F : G'.Hom G :=
    { mapObjects := Over.homMk mo (CategoryTheory.Limits.terminal.hom_ext _ _)
      mapArrows := Over.homMk ma (CategoryTheory.Limits.terminal.hom_ext _ _)
      map_source := by
        apply Over.OverMorphism.ext
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left, hma, hmo,
          hsrcG, hsrcG']
        simp only [Category.assoc, hmid, hmid', hcc, hcc', Category.comp_id, Category.id_comp]
        rw [← Category.assoc ψ GA.source (eqToHom ho.symm), hψs]
        simp only [Category.assoc]
      map_target := by
        apply Over.OverMorphism.ext
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left, hma, hmo,
          htgtG, htgtG']
        simp only [Category.assoc, hmid, hmid', hcc, hcc', Category.comp_id, Category.id_comp]
        rw [← Category.assoc ψ GA.target (eqToHom ho.symm), hψt]
        simp only [Category.assoc]
      map_identity := by
        apply Over.OverMorphism.ext
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left, hma, hmo,
          hunitGform, hunitG'form]
        simp only [Category.assoc, hmid, hmid', hcc, hcc', Category.comp_id, Category.id_comp]
        rw [← Category.assoc GP.unit ψ (eqToHom ha.symm), hψunit]
        simp only [Category.assoc]
      map_comp := by
        intro T f g w w'
        have hwS : (g.left ≫ eqToHom ha') ≫ GP.target = (f.left ≫ eqToHom ha') ≫ GP.source := by
          have hw := congrArg CategoryTheory.Over.Hom.left w
          simp only [CategoryTheory.Over.comp_left] at hw
          have hw2 := congrArg (· ≫ eqToHom ho') hw
          simp only [Category.assoc, hmid, hmid', hcc, hcc', hsrcG', htgtG', Category.comp_id] at hw2
          simpa only [Category.assoc] using hw2.symm
        have hw2' : (g.left ≫ eqToHom ha' ≫ ψ) ≫ GA.target =
            (f.left ≫ eqToHom ha' ≫ ψ) ≫ GA.source := by
          have hw2 := congrArg CategoryTheory.Over.Hom.left w'
          simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left, hma, hsrcG,
            htgtG] at hw2
          have hw3 := congrArg (· ≫ eqToHom ho) hw2
          simp only [Category.assoc, hmid, hmid', hcc, hcc', Category.comp_id, Category.id_comp] at hw3
          simpa only [Category.assoc] using hw3.symm
        apply Over.OverMorphism.ext
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left]
        apply (CategoryTheory.cancel_mono (eqToHom ha)).mp
        have hL : ((G'.compose f g w).left ≫ ma) ≫ eqToHom ha =
            (CategoryTheory.Limits.pullback.lift (g.left ≫ eqToHom ha') (f.left ≫ eqToHom ha')
              hwS ≫ GP.composition) ≫ ψ := by
          show ((CategoryTheory.Limits.pullback.lift f g w ≫ G'.comp).left ≫ ma) ≫ eqToHom ha = _
          simp only [CategoryTheory.Over.comp_left, Category.assoc, hma, hmid, hmid', hcc, hcc',
            Category.comp_id, Category.id_comp]
          rw [← Category.assoc (CategoryTheory.Limits.pullback.lift f g w).left G'.comp.left
            (eqToHom ha' ≫ ψ),
            ← Category.assoc ((CategoryTheory.Limits.pullback.lift f g w).left ≫ G'.comp.left)
              (eqToHom ha') ψ,
            keyG' f g w]
          simp only [Category.assoc]
        have hR : (G.compose (f ≫ Over.homMk ma (CategoryTheory.Limits.terminal.hom_ext _ _))
            (g ≫ Over.homMk ma (CategoryTheory.Limits.terminal.hom_ext _ _)) w').left ≫ eqToHom ha =
            CategoryTheory.Limits.pullback.lift
              ((g.left ≫ eqToHom ha') ≫ ψ) ((f.left ≫ eqToHom ha') ≫ ψ) (by
                simpa only [Category.assoc] using hw2') ≫ GA.composition := by
          show (CategoryTheory.Limits.pullback.lift
              (f ≫ Over.homMk ma (CategoryTheory.Limits.terminal.hom_ext _ _))
              (g ≫ Over.homMk ma (CategoryTheory.Limits.terminal.hom_ext _ _)) w' ≫ G.comp).left ≫
              eqToHom ha = _
          simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left, Category.assoc,
            hma, hmid, hmid', hcc, hcc', Category.comp_id, Category.id_comp]
          rw [← Category.assoc (CategoryTheory.Limits.pullback.lift
              (f ≫ Over.homMk ma (CategoryTheory.Limits.terminal.hom_ext _ _))
              (g ≫ Over.homMk ma (CategoryTheory.Limits.terminal.hom_ext _ _)) w').left
              G.comp.left (eqToHom ha),
            keyG _ _ w']
          simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left, hma,
            Category.assoc, hmid, hmid', hcc, hcc', Category.comp_id, Category.id_comp]
        rw [hL, hR]
        exact hψcomp _ _ hwS hw2' }
  have hFmo : F.mapObjects.left = mo := rfl
  have hFma : F.mapArrows.left = ma := rfl
  -- Cartesian squares, transported along the corner isomorphisms.
  have hsrcPb : IsPullback F.mapArrows.left G'.source.left G.source.left F.mapObjects.left := by
    rw [hFma, hFmo, hsrcG, hsrcG', hma, hmo]
    exact hψsrcPb.of_iso (eqToIso ha'.symm) (eqToIso ha.symm) (eqToIso ho'.symm) (eqToIso ho.symm)
      (by simp [Category.assoc, hcancel, hcancel'])
      (by simp [Category.assoc, hcancel, hcancel'])
      (by simp [Category.assoc, hcancel, hcancel'])
      (by simp [Category.assoc, hcancel, hcancel'])
  have htgtPb : IsPullback F.mapArrows.left G'.target.left G.target.left F.mapObjects.left := by
    rw [hFma, hFmo, htgtG, htgtG', hma, hmo]
    exact hψtgtPb.of_iso (eqToIso ha'.symm) (eqToIso ha.symm) (eqToIso ho'.symm) (eqToIso ho.symm)
      (by simp [Category.assoc, hcancel, hcancel'])
      (by simp [Category.assoc, hcancel, hcancel'])
      (by simp [Category.assoc, hcancel, hcancel'])
      (by simp [Category.assoc, hcancel, hcancel'])
  have hstabPb : IsPullback (Stacks.AlgebraicGeometry.stabilizerMap F).left
      (Stacks.AlgebraicGeometry.stabilizer G').hom (Stacks.AlgebraicGeometry.stabilizer G).hom
      F.mapObjects.left := by
    apply Stacks.AlgebraicGeometry.isPullback_stabilizerMap F htgtPb
    intro T r hr
    have hcrit : (r ≫ eqToHom ha') ≫ ψ ≫ GA.source = (r ≫ eqToHom ha') ≫ ψ ≫ GA.target := by
      have hr2 := congrArg (· ≫ eqToHom ho) hr
      simp only [hFma, hma, hsrcG, htgtG, Category.assoc, hmid, hmid', hcc, hcc',
        Category.comp_id, Category.id_comp] at hr2
      simpa only [Category.assoc] using hr2
    have hres := hψcrit (r ≫ eqToHom ha') hcrit
    simpa only [Category.assoc, hsrcG', htgtG', hmid, hmid', hcc, hcc', Category.comp_id, Category.id_comp]
      using congrArg (· ≫ eqToHom ho'.symm) hres
  -- Representation properties.
  have hrepG : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ V),
      (∃ warr : T ⟶ G.arrows.left,
        warr ≫ G.source.left = u₁ ≫ (eqToIso ho).inv ∧
        warr ≫ G.target.left = u₂ ≫ (eqToIso ho).inv) ↔
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp v).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp v).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T)))) := by
    intro T u₁ u₂
    have hchild := wellNighAffine_coarseInduced_etale_groupoidHom_representation W V S v Rrep ε GA
      hsS htS T u₁ u₂
    constructor
    · rintro ⟨warr, h1, h2⟩
      apply hchild.mp
      refine ⟨warr ≫ eqToHom ha, ?_, ?_⟩
      · have e1 : (eqToIso ho).inv = eqToHom ho.symm := rfl
        rw [e1] at h1
        calc (warr ≫ eqToHom ha) ≫ GA.source = warr ≫ G.source.left ≫ eqToHom ho := by
              rw [Category.assoc, ← hsG]
          _ = u₁ := by rw [← Category.assoc, h1, Category.assoc, hcancel, Category.comp_id]
      · have e1 : (eqToIso ho).inv = eqToHom ho.symm := rfl
        rw [e1] at h2
        calc (warr ≫ eqToHom ha) ≫ GA.target = warr ≫ G.target.left ≫ eqToHom ho := by
              rw [Category.assoc, ← htG]
          _ = u₂ := by rw [← Category.assoc, h2, Category.assoc, hcancel, Category.comp_id]
    · intro hiso
      obtain ⟨warr, h1, h2⟩ := hchild.mpr hiso
      refine ⟨warr ≫ eqToHom ha.symm, ?_, ?_⟩
      · have e1 : (eqToIso ho).inv = eqToHom ho.symm := rfl
        rw [e1]
        calc (warr ≫ eqToHom ha.symm) ≫ G.source.left =
              warr ≫ GA.source ≫ eqToHom ho.symm := by
              rw [Category.assoc, hsrcG,
                ← Category.assoc (eqToHom ha.symm) (eqToHom ha)
                  (GA.source ≫ eqToHom ho.symm),
                hcancel, Category.id_comp]
          _ = u₁ ≫ eqToHom ho.symm := by rw [← Category.assoc, h1]
      · have e1 : (eqToIso ho).inv = eqToHom ho.symm := rfl
        rw [e1]
        calc (warr ≫ eqToHom ha.symm) ≫ G.target.left =
              warr ≫ GA.target ≫ eqToHom ho.symm := by
              rw [Category.assoc, htgtG,
                ← Category.assoc (eqToHom ha.symm) (eqToHom ha)
                  (GA.target ≫ eqToHom ho.symm),
                hcancel, Category.id_comp]
          _ = u₂ ≫ eqToHom ho.symm := by rw [← Category.assoc, h2]
  have hrepG' : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      (∃ warr : T ⟶ G'.arrows.left,
        warr ≫ G'.source.left = u₁ ≫ (eqToIso ho').inv ∧
        warr ≫ G'.target.left = u₂ ≫ (eqToIso ho').inv) ↔
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp vP).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp vP).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 T)))) := by
    intro T u₁ u₂
    have hchild := wellNighAffine_coarseInduced_etale_groupoidHom_representation W' P SP vP RrepP εP
      GP hsSP htSP T u₁ u₂
    constructor
    · rintro ⟨warr, h1, h2⟩
      apply hchild.mp
      refine ⟨warr ≫ eqToHom ha', ?_, ?_⟩
      · have e1 : (eqToIso ho').inv = eqToHom ho'.symm := rfl
        rw [e1] at h1
        calc (warr ≫ eqToHom ha') ≫ GP.source = warr ≫ G'.source.left ≫ eqToHom ho' := by
              rw [Category.assoc, ← hsG']
          _ = u₁ := by rw [← Category.assoc, h1, Category.assoc, hcancel, Category.comp_id]
      · have e1 : (eqToIso ho').inv = eqToHom ho'.symm := rfl
        rw [e1] at h2
        calc (warr ≫ eqToHom ha') ≫ GP.target = warr ≫ G'.target.left ≫ eqToHom ho' := by
              rw [Category.assoc, ← htG']
          _ = u₂ := by rw [← Category.assoc, h2, Category.assoc, hcancel, Category.comp_id]
    · intro hiso
      obtain ⟨warr, h1, h2⟩ := hchild.mpr hiso
      refine ⟨warr ≫ eqToHom ha'.symm, ?_, ?_⟩
      · have e1 : (eqToIso ho').inv = eqToHom ho'.symm := rfl
        rw [e1]
        calc (warr ≫ eqToHom ha'.symm) ≫ G'.source.left =
              warr ≫ GP.source ≫ eqToHom ho'.symm := by
              rw [Category.assoc, hsrcG',
                ← Category.assoc (eqToHom ha'.symm) (eqToHom ha')
                  (GP.source ≫ eqToHom ho'.symm),
                hcancel, Category.id_comp]
          _ = u₁ ≫ eqToHom ho'.symm := by rw [← Category.assoc, h1]
      · have e1 : (eqToIso ho').inv = eqToHom ho'.symm := rfl
        rw [e1]
        calc (warr ≫ eqToHom ha'.symm) ≫ G'.target.left =
              warr ≫ GP.target ≫ eqToHom ho'.symm := by
              rw [Category.assoc, htgtG',
                ← Category.assoc (eqToHom ha'.symm) (eqToHom ha')
                  (GP.target ≫ eqToHom ho'.symm),
                hcancel, Category.id_comp]
          _ = u₂ ≫ eqToHom ho'.symm := by rw [← Category.assoc, h2]
  refine ⟨CategoryTheory.Limits.terminal Scheme.{u}, G, G', F, eqToIso ho, eqToIso ho', ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, hsrcPb, htgtPb, hstabPb, ?_, hrepG, hrepG'⟩
  · rw [ho]; exact hV
  · rw [ha]; exact hSaff
  · rw [ho']; exact hP
  · rw [ha']; exact hSPaff
  · rw [hsrcG]
    haveI : IsFinite GA.source := hsGAfin
    haveI : Flat GA.source := hsGAflat
    haveI : LocallyOfFinitePresentation GA.source := hsGAlfp
    exact (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  · rw [htgtG]
    haveI : IsFinite GA.target := htGAfin
    haveI : Flat GA.target := htGAflat
    haveI : LocallyOfFinitePresentation GA.target := htGAlfp
    exact (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  · rw [hsrcG']
    haveI : IsFinite GP.source := hsGPfin
    haveI : Flat GP.source := hsGPflat
    haveI : LocallyOfFinitePresentation GP.source := hsGPlfp
    exact (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  · rw [htgtG']
    haveI : IsFinite GP.target := htGPfin
    haveI : Flat GP.target := htGPflat
    haveI : LocallyOfFinitePresentation GP.target := htGPlfp
    exact (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  · rw [hFmo, hmo]
    haveI : Etale gP := hgP
    exact inferInstance
  · rw [hFmo, hmo]
    simp

end HodgeAtoms.Stack
