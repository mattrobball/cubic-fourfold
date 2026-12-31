module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.biprod_sections
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.kaehler_pushout
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_sections
import StacksFrontier.AlgebraicGeometry.Scheme.AffineProductSections
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Biprod

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace HodgeAtoms

variable (R : Type u) [CommRing R] {X Y P : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of R))] [Y.Over (Spec (CommRingCat.of R))]
  [P.Over (Spec (CommRingCat.of R))] (a : P ⟶ X) (b : P ⟶ Y)
  [a.IsOver (Spec (CommRingCat.of R))] [b.IsOver (Spec (CommRingCat.of R))]

/-- Over a product of two affine charts, the sum of the two cotangent maps of a fibre product
is bijective on sections. -/
theorem bijective_cotangentMap_sum_app
    (hp : IsPullback a b (X ↘ Spec (CommRingCat.of R)) (Y ↘ Spec (CommRingCat.of R)))
    (U : X.affineOpens) (V : Y.affineOpens) (W : P.affineOpens)
    (hW : W.val = a ⁻¹ᵁ U.val ⊓ b ⁻¹ᵁ V.val) :
    Function.Bijective
      ((biprod.desc (cotangentMap R a) (cotangentMap R b)).app W.val) := by
  letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  letI : Algebra R Γ(Y, V) := ((Y.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  letI : Algebra R Γ(P, W) := ((P.baseRingToStructurePresheaf R).app (op W.val)).hom.toAlgebra
  letI : Algebra Γ(X, U) Γ(P, W) :=
    (a.appLE U.val W.val (hW.le.trans inf_le_left)).hom.toAlgebra
  letI : Algebra Γ(Y, V) Γ(P, W) :=
    (b.appLE V.val W.val (hW.le.trans inf_le_right)).hom.toAlgebra
  haveI : IsScalarTower R Γ(X, U) Γ(P, W) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R a U.val W.val _
  haveI : IsScalarTower R Γ(Y, V) Γ(P, W) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R b V.val W.val _
  haveI : Algebra.IsPushout R Γ(Y, V) Γ(X, U) Γ(P, W) := by
    obtain ⟨e, he1, he2⟩ := masterAffineSectionsTensorEquiv hp U.property V.property hW
    exact masterAlgebraIsPushout_of_tensorEquiv e he1 he2
  exact bijective_biprodDesc_app (cotangentMap R a) (cotangentMap R b) W.val
    (pullbackRelativeDifferentialsSectionsEquiv R a U W (hW.le.trans inf_le_left)).toAddEquiv
    (pullbackRelativeDifferentialsSectionsEquiv R b V W (hW.le.trans inf_le_right)).toAddEquiv
    (relativeDifferentialsSectionsEquiv R P W).toAddEquiv
    (KaehlerDifferential.mapBaseChange R Γ(X, U) Γ(P, W)).toAddMonoidHom
    (KaehlerDifferential.mapBaseChange R Γ(Y, V) Γ(P, W)).toAddMonoidHom
    (cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R a U W _)
    (cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R b V W _)
    (kaehlerPushout_bijective R Γ(X, U) Γ(Y, V) Γ(P, W))

/-- The cotangent sheaf of a fibre product over an affine base is the direct sum of the pulled
back cotangent sheaves of the two factors, through the two cotangent maps. -/
theorem isIso_cotangentMap_sum
    (hp : IsPullback a b (X ↘ Spec (CommRingCat.of R)) (Y ↘ Spec (CommRingCat.of R))) :
    IsIso (biprod.desc (cotangentMap R a) (cotangentMap R b)) := by
  haveI := Scheme.Modules.isQuasicoherent_biprod
    ((Scheme.Modules.pullback a).obj (X.relativeDifferentials R))
    ((Scheme.Modules.pullback b).obj (Y.relativeDifferentials R))
  have hW : ∀ p : X.affineOpens × Y.affineOpens,
      IsAffineOpen (a ⁻¹ᵁ p.1.val ⊓ b ⁻¹ᵁ p.2.val) := fun p =>
    Stacks.AffineProduct.isAffineOpen_prodOpen a b hp p.1.property p.2.property
  refine Scheme.Modules.Hom.isIso_of_bijective_app _
    (U := fun p : X.affineOpens × Y.affineOpens => a ⁻¹ᵁ p.1.val ⊓ b ⁻¹ᵁ p.2.val) hW ?_
    fun p => bijective_cotangentMap_sum_app R a b hp p.1 p.2 ⟨_, hW p⟩ rfl
  rw [eq_top_iff]
  intro y _
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (TopologicalSpace.Opens.mem_top (a y))
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y)
    (TopologicalSpace.Opens.mem_top (b y))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(⟨U, hU⟩, ⟨V, hV⟩), ⟨hyU, hyV⟩⟩

end HodgeAtoms
