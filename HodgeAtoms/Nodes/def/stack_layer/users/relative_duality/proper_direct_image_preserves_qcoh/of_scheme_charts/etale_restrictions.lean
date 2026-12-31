module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Quasi-coherence of a module on the small étale site is local on its objects,
for any sheaf of rings on that site. -/
@[blueprint "HodgeAtoms.Stack.etaleQCLocalityForRingSheaf"]
theorem etaleQCLocalityForRingSheaf (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X)
    (R : Sheaf (etaleTopology X.toSchPseudofunctor) RingCat.{u + 1})
    (M : SheafOfModules.{u + 1} R) :
    M.IsQuasicoherent ↔
      ∀ U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, (M.over U).IsQuasicoherent := by
  constructor
  · intro hM U
    have : M.IsQuasicoherent := hM
    have : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks X.toSchPseudofunctor
    have : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasBinaryProducts X hX
    exact SheafOfModules.isQuasicoherent_over (R := R) M U
  · intro hU
    let Y : AlgebraicSpaceEtaleObject X.toSchPseudofunctor →
      AlgebraicSpaceEtaleObject X.toSchPseudofunctor := id
    have hcov : (etaleTopology X.toSchPseudofunctor).CoversTop Y := by
      intro W
      refine GrothendieckTopology.covering_of_eq_top _ ?_
      ext Z f
      simp only [Sieve.top_apply, iff_true]
      exact ⟨Z, ⟨𝟙 Z⟩⟩
    have : ∀ U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, (M.over U).IsQuasicoherent := hU
    exact SheafOfModules.IsQuasicoherent.of_coversTop (R := R) M Y hcov

/-- If every restriction of every cohomology sheaf of a derived module on a
Deligne--Mumford stack is quasi-coherent, then every cohomology sheaf is
quasi-coherent on the stack. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.etale_restrictions"]
theorem cohomologyQuasicoherentOfEtaleRestrictions {S : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) :
    letI : HasDerivedCategory
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
        HasDerivedCategory.standard _
    ∀ M : DerivedCategory
        (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))),
      (∀ i : ℤ,
        ∀ U : AlgebraicSpaceEtaleObject S.toSchPseudofunctor,
          (((HomologicalComplexUpToQuasiIso.homologyFunctor
            (C := SheafOfModules.{u + 1}
              (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
            (c := ComplexShape.up ℤ) i).obj M).over U).IsQuasicoherent) →
      ∀ i : ℤ,
        SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
          ((HomologicalComplexUpToQuasiIso.homologyFunctor
            (C := SheafOfModules.{u + 1}
              (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
            (c := ComplexShape.up ℤ) i).obj M) := by
  intro M hM i
  letI : HasDerivedCategory
    (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
  exact (etaleQCLocalityForRingSheaf S hS
    (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
    ((HomologicalComplexUpToQuasiIso.homologyFunctor
      (C := SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
      (c := ComplexShape.up ℤ) i).obj M)).2 (hM i)

/-- It is enough to check quasi-coherence of each cohomology sheaf on affine
étale objects: those objects cover the small étale site. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.affine_etale_restrictions"]
theorem cohomologyQuasicoherentOfAffineEtaleRestrictions {S : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) :
    letI : HasDerivedCategory
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
        HasDerivedCategory.standard _
    ∀ M : DerivedCategory
        (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))),
      (∀ i : ℤ,
        ∀ U : AlgebraicSpaceEtaleObject S.toSchPseudofunctor,
          IsAffineEtaleObject U →
          (((HomologicalComplexUpToQuasiIso.homologyFunctor
            (C := SheafOfModules.{u + 1}
              (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
            (c := ComplexShape.up ℤ) i).obj M).over U).IsQuasicoherent) →
      ∀ i : ℤ,
        SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
          ((HomologicalComplexUpToQuasiIso.homologyFunctor
            (C := SheafOfModules.{u + 1}
              (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
            (c := ComplexShape.up ℤ) i).obj M) := by
  intro M hM i
  letI : HasDerivedCategory
    (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
  obtain ⟨I, U, hcover, hAffine⟩ := dmAffineEtale_coversTop S hS
  letI : ∀ j : I,
      (((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
        (c := ComplexShape.up ℤ) i).obj M).over (U j)).IsQuasicoherent := by
    intro j
    exact hM i (U j) (hAffine j)
  exact SheafOfModules.IsQuasicoherent.of_coversTop
    (R := ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
    ((HomologicalComplexUpToQuasiIso.homologyFunctor
      (C := SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
      (c := ComplexShape.up ℤ) i).obj M) U hcover

end HodgeAtoms.Stack
