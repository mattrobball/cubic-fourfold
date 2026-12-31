module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A locally finite type structure map on one smooth atlas can be witnessed after a smooth
surjective refinement of any other smooth atlas. -/
@[blueprint "stack_lft_atlas_transfer"]
theorem stack_lft_atlas_transfer
    {T : Scheme.{u}} (Y : StackOver T)
    (A₀ A' : SmoothAtlas Y.X.toSchPseudofunctor)
    (hA₀ : LocallyOfFiniteType (Y.atlasStr A₀)) :
    ∃ (W : Scheme.{u}) (w' : W ⟶ A'.U),
      Smooth w' ∧ Surjective w' ∧
        LocallyOfFiniteType (w' ≫ Y.atlasStr A') := by
  have str_nat : ∀ {V U : Scheme.{u}} (g : V ⟶ U)
      (m : Y.X.toSchPseudofunctor.obj ⟨op U⟩),
      g ≫ Y.str m = Y.str ((Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj m) := by
    intro V U g m
    have hnat := (Y.toBase.naturality g.op.toLoc)
    have e := (Cat.Hom.toNatIso hnat).app m
    have hz : ((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((Y.toBase.app ⟨op U⟩).toFunctor.obj m)
        = (Y.toBase.app ⟨op V⟩).toFunctor.obj
          ((Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj m) :=
      pt_injective (P := yoneda.obj T) (hom_eq (yoneda.obj T) e.hom).symm
    calc g ≫ Y.str m
        = pt (yoneda.obj T)
            (((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
              ((Y.toBase.app ⟨op U⟩).toFunctor.obj m)) := by
          show g ≫ pt (yoneda.obj T) ((Y.toBase.app ⟨op U⟩).toFunctor.obj m) = _
          exact (pt_map (yoneda.obj T) g _).symm
      _ = pt (yoneda.obj T)
            ((Y.toBase.app ⟨op V⟩).toFunctor.obj
              ((Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj m)) := by rw [hz]
      _ = Y.str ((Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj m) := rfl
  -- the 2-fibre product h_{A₀.U} ×_Y h_{A'.U}, represented by an algebraic space
  obtain ⟨R, hRsm⟩ := (A₀.isSmooth).2.2 A'.U A'.map
  cases R with
  | mk Rspace RisAlg Requiv RisEq Rnat =>
    set rep : SpaceRep A₀.map A'.map := ⟨Rspace, RisAlg, Requiv, RisEq, Rnat⟩ with hrep_def
    obtain ⟨W, a, ha⟩ := RisAlg.exists_etaleAtlas
    set π : EtalePresentation Rspace := ⟨W, a, ha⟩
    set w' := yoneda.preimage (π.a ≫ rep.toBase) with hw'
    refine ⟨W, w', ?_, ?_, ?_⟩
    · exact (holdsViaSome_iff_holdsViaEvery (Or.inl rfl) RisAlg rep.toBase).mp hRsm π
    · obtain ⟨-, -, hrep₀s⟩ := A₀.isSurjective
      obtain ⟨R₂, hR₂⟩ := hrep₀s A'.U A'.map
      have hO : HoldsViaSome @Surjective rep.toBase :=
        (representation_invariance (Or.inr (Or.inl rfl)) R₂ rep).mp hR₂
      exact (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) RisAlg rep.toBase).mp hO π
    · -- the swapped representation, giving the source projection W ⟶ A₀.U as smooth
      obtain ⟨O', hspace, hswap⟩ :=
        atlas_pair_common_smooth_refinement_chart_projection_swapped_representation
          A₀.map A'.map rep
      obtain ⟨O'space, O'isAlg, O'equiv, O'isEq, O'nat⟩ := O'
      cases hspace
      obtain ⟨-, -, hrep'⟩ := A'.isSmooth
      obtain ⟨R₁', hR₁'⟩ := hrep' A₀.U A₀.map
      set O'' : SpaceRep A'.map A₀.map := ⟨Rspace, O'isAlg, O'equiv, O'isEq, O'nat⟩
      have hO' : HoldsViaSome @Smooth O''.toBase :=
        (representation_invariance (Or.inl rfl) R₁' O'').mp hR₁'
      set p := yoneda.preimage (π.a ≫ O''.toBase) with hp
      have hpSmooth : Smooth p :=
        (holdsViaSome_iff_holdsViaEvery (Or.inl rfl) O'isAlg O''.toBase).mp hO' π
      -- the comparison object over W and its components
      set r := π.a.app (op W) (𝟙 W) with hr
      set q := (Requiv (op W)).obj
        (show ULift.{u + 1} (Discrete (Rspace.obj (op W))) from ⟨⟨r⟩⟩) with hq
      set p₀ := pt (yoneda.obj A₀.U) q.fst with hp₀
      set p' := pt (yoneda.obj A'.U) q.snd with hp'
      set e := q.iso with he
      -- p is the first projection p₀, and w' the second p'
      have hmap : π.a ≫ O''.toBase = yoneda.map p₀ := by
        apply yonedaEquiv.injective
        change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A₀.U) (op W)
          ((O'equiv (op W)).obj
          (show ULift.{u + 1} (Discrete (Rspace.obj (op W))) from ⟨⟨r⟩⟩)).snd = 𝟙 W ≫ p₀
        rw [← hswap (op W) r]
        exact (Category.id_comp _).symm
      have hmap' : π.a ≫ rep.toBase = yoneda.map p' := by
        apply yonedaEquiv.injective
        change pt (yoneda.obj A'.U) q.snd = 𝟙 W ≫ p'
        exact (Category.id_comp _).symm
      have hp_eq : p = p₀ := yoneda.map_injective (by
        have h3 : yoneda.map (yoneda.preimage (π.a ≫ O''.toBase)) = yoneda.map p₀ := by
          rw [yoneda.map_preimage]; exact hmap
        rwa [← hp] at h3)
      have hw_eq : w' = p' := yoneda.map_injective (by
        have h4 : yoneda.map (yoneda.preimage (π.a ≫ rep.toBase)) = yoneda.map p' := by
          rw [yoneda.map_preimage]; exact hmap'
        rwa [← hw'] at h4)
      -- the two liftings are isomorphic, hence equal, over W
      have hpq : (show ULift.{u + 1} (Discrete (W ⟶ A₀.U)) from ⟨⟨p⟩⟩) = q.fst :=
        pt_injective (P := yoneda.obj A₀.U)
          (by rw [show pt (yoneda.obj A₀.U) ⟨⟨p⟩⟩ = p from rfl]; exact hp_eq)
      have hwq : (show ULift.{u + 1} (Discrete (W ⟶ A'.U)) from ⟨⟨w'⟩⟩) = q.snd :=
        pt_injective (P := yoneda.obj A'.U)
          (by rw [show pt (yoneda.obj A'.U) ⟨⟨w'⟩⟩ = w' from rfl]; exact hw_eq)
      -- the structure maps of w' through A' and of p through A₀ agree
      set x' := (A'.map.app ⟨op A'.U⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A'.U ⟶ A'.U)) from ⟨⟨𝟙 A'.U⟩⟩) with hx'
      set x₀ := (A₀.map.app ⟨op A₀.U⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A₀.U ⟶ A₀.U)) from ⟨⟨𝟙 A₀.U⟩⟩) with hx₀
      have hnat' := (Cat.Hom.toNatIso (A'.map.naturality w'.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (A'.U ⟶ A'.U)) from ⟨⟨𝟙 A'.U⟩⟩)
      have iso1 : (Y.X.toSchPseudofunctor.map w'.op.toLoc).toFunctor.obj x'
          ≅ (A'.map.app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ A'.U)) from ⟨⟨w'⟩⟩) := hnat'.symm
      have hnat₀ := (Cat.Hom.toNatIso (A₀.map.naturality p.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (A₀.U ⟶ A₀.U)) from ⟨⟨𝟙 A₀.U⟩⟩)
      have iso2 : (Y.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x₀
          ≅ (A₀.map.app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ A₀.U)) from ⟨⟨p⟩⟩) := hnat₀.symm
      -- the two images of the structure map objects are isomorphic, hence equal under the
      -- discrete structure-map pseudofunctor
      have hw_pt : pt (yoneda.obj T) ((Y.toBase.app ⟨op W⟩).toFunctor.obj
            ((Y.X.toSchPseudofunctor.map w'.op.toLoc).toFunctor.obj x'))
          = pt (yoneda.obj T) ((Y.toBase.app ⟨op W⟩).toFunctor.obj
            ((Y.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x₀)) := by
        have e1 : (Y.toBase.app ⟨op W⟩).toFunctor.obj
              ((Y.X.toSchPseudofunctor.map w'.op.toLoc).toFunctor.obj x')
            ≅ (Y.toBase.app ⟨op W⟩).toFunctor.obj
              ((A₀.map.app ⟨op W⟩).toFunctor.obj q.fst) := by
          refine (Y.toBase.app ⟨op W⟩).toFunctor.mapIso iso1 ≪≫ ?_
          rw [hwq]
          exact (Y.toBase.app ⟨op W⟩).toFunctor.mapIso e.symm
        have e2 : (Y.toBase.app ⟨op W⟩).toFunctor.obj
              ((Y.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x₀)
            ≅ (Y.toBase.app ⟨op W⟩).toFunctor.obj
              ((A₀.map.app ⟨op W⟩).toFunctor.obj q.fst) := by
          refine (Y.toBase.app ⟨op W⟩).toFunctor.mapIso iso2 ≪≫ ?_
          rw [hpq]
        have e3 : (Y.toBase.app ⟨op W⟩).toFunctor.obj
              ((Y.X.toSchPseudofunctor.map w'.op.toLoc).toFunctor.obj x')
            ≅ (Y.toBase.app ⟨op W⟩).toFunctor.obj
              ((Y.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x₀) :=
          e1 ≪≫ e2.symm
        exact hom_eq (yoneda.obj T) e3.hom
      have hcomp : w' ≫ Y.atlasStr A' = p ≫ Y.atlasStr A₀ := by
        rw [show Y.atlasStr A' = Y.str x' from rfl, show Y.atlasStr A₀ = Y.str x₀ from rfl]
        rw [str_nat w' x', str_nat p x₀]
        exact hw_pt
      -- conclude by composition stability
      have : Smooth p := hpSmooth
      have hpLFT : LocallyOfFiniteType p := inferInstance
      rw [hcomp]
      exact inferInstanceAs (LocallyOfFiniteType (p ≫ Y.atlasStr A₀))

end HodgeAtoms.Stack
