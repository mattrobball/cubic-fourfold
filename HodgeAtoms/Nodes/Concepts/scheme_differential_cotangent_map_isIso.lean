module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_differential_cotangent_map
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Etale
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Functoriality
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.OpenImmersion

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- The cotangent pullback map of an isomorphism of schemes over an arbitrary base is an
isomorphism. -/
instance schemeDifferentialCotangentMap_isIso {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ S) {g' : X ⟶ S} (h : f ≫ g = g') [IsIso f] :
    IsIso (schemeDifferentialCotangentMap f g h) := by
  subst h
  show IsIso (schemeDifferentialCotangentMap f g rfl)
  let e : (schemeDifferentialPair g).1 ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials g :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap g)).symm
  let e' : (schemeDifferentialPair (f ≫ g)).1 ≅
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (f ≫ g) :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap (f ≫ g))).symm
  have hcompat : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation g).postcomp e.inv.val =
      (schemeDifferentialPair g).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap g)
  have hcompat' : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).postcomp
      e'.inv.val = (schemeDifferentialPair (f ≫ g)).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap (f ≫ g))
  have key : ∀ {n : (Scheme.Modules.pullback f).obj (schemeDifferentialPair g).1 ⟶
        (schemeDifferentialPair (f ≫ g)).1},
      (∀ (U : Y.Opens) (b : Y.sheaf.obj.obj (op U)),
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ n).app U)
            ((schemeDifferentialPair g).2.d b) =
          (schemeDifferentialPair (f ≫ g)).2.d (f.c.app (op U) b)) →
      (Scheme.Modules.pullback f).map e.inv ≫ n ≫ e'.hom =
        Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap f g (f ≫ g) (𝟙 S)
          (CategoryTheory.Category.comp_id (f ≫ g)).symm := by
    intro n hn
    refine (Stacks.AlgebraicGeometry.Scheme.Hom.isRelativeDifferentialsMap_iff_eq f g (f ≫ g) (𝟙 S)
      (CategoryTheory.Category.comp_id (f ≫ g)).symm _).mp ?_
    intro U a
    have h1 : e.inv.val.app (op U)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation g).d a) =
        (schemeDifferentialPair g).2.d a :=
      PresheafOfModulesOfCommRing.Derivation.congr_d hcompat a
    have h3 : Scheme.Modules.Hom.app e'.hom (f ⁻¹ᵁ U)
        ((schemeDifferentialPair (f ≫ g)).2.d (f.c.app (op U) a)) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a) := by
      have hc : e'.inv.val.app (op (f ⁻¹ᵁ U))
          ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a)) =
          (schemeDifferentialPair (f ≫ g)).2.d (f.c.app (op U) a) :=
        PresheafOfModulesOfCommRing.Derivation.congr_d hcompat' (f.c.app (op U) a)
      have hcomp : e'.hom.val.app (op (f ⁻¹ᵁ U))
          (e'.inv.val.app (op (f ⁻¹ᵁ U))
            ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a))) =
          (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a) := by
        have h := congrArg
          (fun φ : Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (f ≫ g) ⟶
              Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (f ≫ g) =>
            φ.val.app (op (f ⁻¹ᵁ U))
              ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a)))
          e'.inv_hom_id
        exact h
      exact (congrArg (Scheme.Modules.Hom.app e'.hom (f ⁻¹ᵁ U)) hc.symm).trans hcomp
    have hhomEq : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((Scheme.Modules.pullback f).map e.inv ≫ n ≫ e'.hom) =
        e.inv ≫ ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ n ≫
          (Scheme.Modules.pushforward f).map e'.hom) :=
      Eq.trans
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left _ _)
        (congrArg (e.inv ≫ ·)
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_right _ _))
    have hA : (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((Scheme.Modules.pullback f).map e.inv ≫ n ≫ e'.hom)).app U)
          ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation g).d a) =
        ((Scheme.Modules.pushforward f).map e'.hom).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ n).app U
            (e.inv.val.app (op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation g).d a))) := by
      rw [hhomEq]
      rfl
    have hB : ((Scheme.Modules.pushforward f).map e'.hom).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ n).app U
            (e.inv.val.app (op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation g).d a))) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a) :=
      (congrArg (fun x => ((Scheme.Modules.pushforward f).map e'.hom).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ n).app U x)) h1).trans
        ((congrArg (((Scheme.Modules.pushforward f).map e'.hom).app U) (hn U a)).trans
          ((congrArg (· ((schemeDifferentialPair (f ≫ g)).2.d (f.c.app (op U) a)))
            (Scheme.Modules.pushforward_map_app f e'.hom U)).trans h3))
    exact hA.trans hB
  have hT : (Scheme.Modules.pullback f).map e.inv ≫
      schemeDifferentialCotangentMap f g rfl ≫ e'.hom =
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap f g (f ≫ g) (𝟙 S)
        (CategoryTheory.Category.comp_id (f ≫ g)).symm :=
    key (schemeDifferentialCotangentMap_adj_d f g rfl)
  have hIsoT : IsIso (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap f g (f ≫ g) (𝟙 S)
        (CategoryTheory.Category.comp_id (f ≫ g)).symm) :=
    Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isIso f g (f ≫ g) (𝟙 S)
      (CategoryTheory.Category.comp_id (f ≫ g)).symm
  have hmap : (Scheme.Modules.pullback f).map e.hom ≫ (Scheme.Modules.pullback f).map e.inv =
      𝟙 ((Scheme.Modules.pullback f).obj (schemeDifferentialPair g).1) :=
    (((Scheme.Modules.pullback f).map_comp e.hom e.inv).symm.trans
      (congrArg _ e.hom_inv_id)).trans ((Scheme.Modules.pullback f).map_id _)
  have hid' : e'.hom ≫ e'.inv = 𝟙 (schemeDifferentialPair (f ≫ g)).1 := e'.hom_inv_id
  have hφ : schemeDifferentialCotangentMap f g rfl =
      (Scheme.Modules.pullback f).map e.hom ≫
        Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap f g (f ≫ g) (𝟙 S)
          (CategoryTheory.Category.comp_id (f ≫ g)).symm ≫ e'.inv := by
    calc schemeDifferentialCotangentMap f g rfl =
          𝟙 _ ≫ (schemeDifferentialCotangentMap f g rfl ≫ 𝟙 _) :=
          ((CategoryTheory.Category.id_comp _).trans
            (CategoryTheory.Category.comp_id _)).symm
      _ = ((Scheme.Modules.pullback f).map e.hom ≫ (Scheme.Modules.pullback f).map e.inv) ≫
            (schemeDifferentialCotangentMap f g rfl ≫ (e'.hom ≫ e'.inv)) :=
          congrArg₂ (· ≫ ·) hmap.symm (congrArg (schemeDifferentialCotangentMap f g rfl ≫ ·) hid'.symm)
      _ = (Scheme.Modules.pullback f).map e.hom ≫
            ((Scheme.Modules.pullback f).map e.inv ≫
              (schemeDifferentialCotangentMap f g rfl ≫ (e'.hom ≫ e'.inv))) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (Scheme.Modules.pullback f).map e.hom ≫
            (((Scheme.Modules.pullback f).map e.inv ≫ schemeDifferentialCotangentMap f g rfl) ≫
              (e'.hom ≫ e'.inv)) :=
          congrArg ((Scheme.Modules.pullback f).map e.hom ≫ ·)
            (CategoryTheory.Category.assoc _ _ _).symm
      _ = (Scheme.Modules.pullback f).map e.hom ≫
            ((((Scheme.Modules.pullback f).map e.inv ≫ schemeDifferentialCotangentMap f g rfl) ≫
              e'.hom) ≫ e'.inv) :=
          congrArg ((Scheme.Modules.pullback f).map e.hom ≫ ·)
            (CategoryTheory.Category.assoc _ _ _).symm
      _ = (Scheme.Modules.pullback f).map e.hom ≫
            (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap f g (f ≫ g) (𝟙 S)
              (CategoryTheory.Category.comp_id (f ≫ g)).symm ≫ e'.inv) :=
          congrArg ((Scheme.Modules.pullback f).map e.hom ≫ ·) (congrArg (· ≫ e'.inv) hT)
      _ = (Scheme.Modules.pullback f).map e.hom ≫
            Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap f g (f ≫ g) (𝟙 S)
              (CategoryTheory.Category.comp_id (f ≫ g)).symm ≫ e'.inv :=
          (CategoryTheory.Category.assoc _ _ _).symm
  rw [hφ]
  have hmap' : (Scheme.Modules.pullback f).map e.inv ≫ (Scheme.Modules.pullback f).map e.hom =
      𝟙 ((Scheme.Modules.pullback f).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials g)) :=
    (((Scheme.Modules.pullback f).map_comp e.inv e.hom).symm.trans
      (congrArg _ e.inv_hom_id)).trans ((Scheme.Modules.pullback f).map_id _)
  have hA : IsIso ((Scheme.Modules.pullback f).map e.hom) := ⟨(Scheme.Modules.pullback f).map e.inv, hmap, hmap'⟩
  have hB : IsIso e'.inv := ⟨e'.hom, e'.inv_hom_id, e'.hom_inv_id⟩
  haveI := hIsoT
  have hRB : IsIso (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap f g (f ≫ g) (𝟙 S)
        (CategoryTheory.Category.comp_id (f ≫ g)).symm ≫ e'.inv) :=
    (CategoryTheory.isIso_comp_left_iff _ _).mpr hB
  haveI := hA
  exact (CategoryTheory.isIso_comp_left_iff _ _).mpr hRB

end HodgeAtoms
