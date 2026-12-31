module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.lift_linearization_general
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.lin_compat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The canonical map of a square is determined by its values on sections. -/
theorem isStackModuleCellMap_unique {W F Z X : StackInGroupoids.{0}}
    (pW : W.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
    (f : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (w : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (pZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (cell : pW ≫ f ≅ w ≫ pZ) (D : StackFiniteLocallyFreeModule X)
    {s t : (stackFiniteLocallyFree_pullback w (stackFiniteLocallyFree_pullback pZ D)).carrier ⟶
      (stackFiniteLocallyFree_pullback pW (stackFiniteLocallyFree_pullback f D)).carrier}
    (hs : IsStackModuleCellMap pW f w pZ cell D s)
    (ht : IsStackModuleCellMap pW f w pZ cell D t) : s = t := by
  rw [isStackModuleCellMap_iff] at hs ht
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro y
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (hs y.unop x).trans (ht y.unop x).symm

/-- Two bundles on a stack which induce the same linearization on an fppf atlas, for the cell of
its self-intersection, are isomorphic. -/
theorem exists_carrierIso_of_quotientLinearizations {S : Scheme.{0}} [CompactSpace S]
    (F : StackOver S) {Q P : StackInGroupoids.{0}} (t : StackInGroupoids.Hom F.X Q)
    (p a : StackInGroupoids.Hom P F.X)
    (hF : IsDeligneMumford F.X) (hFft : dmFiniteTypeProperStacks.IsFiniteTypeStack F)
    (hP : IsDeligneMumford P)
    (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (cart : IsTwoCartesianWithCell (F := F.X) (X := Q) (F' := P) (X' := F.X) t t p a cell)
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.X.toSchPseudofunctor.CoGrothendieck)
        (f : (Pseudofunctor.CoGrothendieck.map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (D D' : StackFiniteLocallyFreeModule Q) (M : DifferentialStackModules F.X)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison F.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D)) ≅ M)
    (e' : (SheafOfModules.restrictScalars (structureSheafComparison F.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D')) ≅ M)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M)
    (h : IsQuotientModuleLinearization t p a hF hP D M e cell lin)
    (h' : IsQuotientModuleLinearization t p a hF hP D' M e' cell lin) :
    Nonempty (D.carrier ≅ D'.carrier) := by
  obtain ⟨φ, hφ⟩ := exists_carrierIso_of_etaleIso F hF hFft
    (stackFiniteLocallyFree_pullback t D) (stackFiniteLocallyFree_pullback t D') (e ≪≫ e'.symm)
  obtain ⟨c, c', hc, hc', hsq⟩ := quotient_linearizations_intertwine t p a hF hP D D' M e e'
    cell lin h h' φ.hom hφ
  have h₁ := isStackModuleCellMap_unique p t a t cell D hc
    (isStackModuleCellMap_stackModuleCellMap p t a t cell D)
  have h₂ := isStackModuleCellMap_unique p t a t cell D' hc'
    (isStackModuleCellMap_stackModuleCellMap p t a t cell D')
  subst h₁
  subst h₂
  obtain ⟨ψ, -⟩ := exists_carrierIso_of_atlasIso t p a cell cart cover D D' φ hsq
  exact ⟨ψ⟩

end HodgeAtoms
