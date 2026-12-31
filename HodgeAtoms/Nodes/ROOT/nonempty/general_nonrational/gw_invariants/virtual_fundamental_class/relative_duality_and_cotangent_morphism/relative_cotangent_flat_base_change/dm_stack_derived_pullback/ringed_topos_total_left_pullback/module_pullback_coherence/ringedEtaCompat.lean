module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageMapOfEta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

/-! # Ring compatibility of maps of inverse images

The condition under which a natural transformation `η : f.L ⟶ f'.L` of inverse
images is compatible with the ring structure maps (the hypothesis of
`moduleDirectImageMapOfEta`) passes to composites and to whiskering by a
precomposed ringed-topos morphism, and holds for both directions of an
invertible ringed 2-morphism. -/

public section

open CategoryTheory
universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- Ring-compatible maps of inverse images compose. -/
theorem ringedEtaCompat_comp {f g h : RingedToposMorphism R S}
    (η : f.geometric.L ⟶ g.geometric.L) (η' : g.geometric.L ⟶ h.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R S
          g.structureMap) ≫
      (conjugateEquiv g.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap))
    (hη' : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction h.geometric).homEquiv R S
          h.structureMap) ≫
      (conjugateEquiv h.geometric.adj g.geometric.adj η').app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R S
          g.structureMap)) :
    (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction h.geometric).homEquiv R S
          h.structureMap) ≫
      (conjugateEquiv h.geometric.adj f.geometric.adj (η ≫ η')).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap) := by
  rw [← conjugateEquiv_comp h.geometric.adj g.geometric.adj f.geometric.adj η' η,
    NatTrans.comp_app]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (conjugateEquiv g.geometric.adj f.geometric.adj η).app _) hη').trans hη)

/-- Ring compatibility of a map of inverse images is stable under whiskering on
the left by the inverse image of a precomposed ringed-topos morphism. -/
theorem ringedEtaCompat_whiskerLeft {B : Type w} [Category.{w} B]
    {H : GrothendieckTopology B} {T : Sheaf H CommRingCat.{w}}
    (ε : RingedToposMorphism R S) {π σ : RingedToposMorphism S T}
    (η : π.geometric.L ⟶ σ.geometric.L)
    (hη : (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction σ.geometric).homEquiv S T
          σ.structureMap) ≫
      (conjugateEquiv σ.geometric.adj π.geometric.adj η).app
        ((sheafCompose H (forget CommRingCat.{w})).obj T) =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction π.geometric).homEquiv S T
          π.structureMap)) :
    (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction
          (RingedToposMorphism.comp ε σ).geometric).homEquiv R T
          (RingedToposMorphism.comp ε σ).structureMap) ≫
      (conjugateEquiv (RingedToposMorphism.comp ε σ).geometric.adj
          (RingedToposMorphism.comp ε π).geometric.adj
          (Functor.whiskerLeft ε.geometric.L η :
            (RingedToposMorphism.comp ε π).geometric.L ⟶
              (RingedToposMorphism.comp ε σ).geometric.L)).app
        ((sheafCompose H (forget CommRingCat.{w})).obj T) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction
          (RingedToposMorphism.comp ε π).geometric).homEquiv R T
          (RingedToposMorphism.comp ε π).structureMap) := by
  have hconj : conjugateEquiv (RingedToposMorphism.comp ε σ).geometric.adj
      (RingedToposMorphism.comp ε π).geometric.adj
      (Functor.whiskerLeft ε.geometric.L η :
        (RingedToposMorphism.comp ε π).geometric.L ⟶
          (RingedToposMorphism.comp ε σ).geometric.L) =
      (Functor.whiskerRight (conjugateEquiv σ.geometric.adj π.geometric.adj η) ε.geometric.R :
        (RingedToposMorphism.comp ε σ).geometric.R ⟶
          (RingedToposMorphism.comp ε π).geometric.R) :=
    conjugateEquiv_whiskerLeft σ.geometric.adj π.geometric.adj ε.geometric.adj η
  rw [hconj, ringedDirectImage_adjMap_laws.2.1 ε σ, ringedDirectImage_adjMap_laws.2.1 ε π]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (ε.geometric.R.map_comp _ _).symm.trans (congrArg ε.geometric.R.map hη)

/-- The forward direction of an invertible ringed 2-morphism is ring compatible. -/
theorem ringedEtaCompat_iso_hom {f g : RingedToposMorphism R S}
    (e : RingedToposMorphism.Iso f g) :
    (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R S
          g.structureMap) ≫
      (conjugateEquiv g.geometric.adj f.geometric.adj e.toGeometricIso.alpha.hom).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap) := by
  have hinv : conjugateEquiv g.geometric.adj f.geometric.adj e.toGeometricIso.alpha.hom =
      e.toGeometricIso.beta.inv := by
    rw [geometricIso_beta_eq_conjugate e.toGeometricIso]; rfl
  have h := ringedDirectImage_adjMap_laws.2.2 e
  rw [hinv, ← h]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (e.toGeometricIso.beta.hom_inv_id_app _)).trans (Category.comp_id _))

/-- The inverse direction of an invertible ringed 2-morphism is ring compatible. -/
theorem ringedEtaCompat_iso_inv {f g : RingedToposMorphism R S}
    (e : RingedToposMorphism.Iso f g) :
    (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap) ≫
      (conjugateEquiv f.geometric.adj g.geometric.adj e.toGeometricIso.alpha.inv).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R S
          g.structureMap) := by
  have hhom : conjugateEquiv f.geometric.adj g.geometric.adj e.toGeometricIso.alpha.inv =
      e.toGeometricIso.beta.hom := by
    rw [geometricIso_beta_eq_conjugate e.toGeometricIso]; rfl
  rw [hhom]
  exact ringedDirectImage_adjMap_laws.2.2 e

end CategoryTheory.Sheaf
