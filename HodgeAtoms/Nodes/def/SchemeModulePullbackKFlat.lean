module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.«def».SchemeModulePullbackFlatTerms
import HodgeAtoms.Nodes.«def».SchemeModulePullbackKFlatTerms
import HodgeAtoms.Nodes.«def».SchemeModulePullbackQuasiIso

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- Degreewise scheme pullback preserves K-flat complexes with flat terms and
quasi-isomorphisms between them. -/
@[blueprint "scheme_module_pullback_kflat"]
theorem schemeModulePullbackPreservesKFlat {X Y : Scheme.{u}} (f : X ⟶ Y) :
    letI : MonoidalPreadditive Y.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    letI : MonoidalPreadditive X.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    ∀ (P Q : CochainComplex Y.Modules ℤ),
      (∀ i, _root_.Flat.{u} Y.sheaf (P.X i)) →
        (∀ i, _root_.Flat.{u} Y.sheaf (Q.X i)) →
        CochainComplex.IsKFlat P → CochainComplex.IsKFlat Q →
        (CochainComplex.IsKFlat (((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ∧
          ∀ i, _root_.Flat.{u} X.sheaf
            ((((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).X i)) ∧
          ∀ (g : P ⟶ Q), QuasiIso g →
            QuasiIso (((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map g) := by
  intro P Q hPflat hQflat hPK hQK
  haveI : MonoidalPreadditive Y.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
  haveI : MonoidalPreadditive X.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have hPullK : CochainComplex.IsKFlat
      (((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
    schemeModulePullbackKFlatTerms f P hPflat hPK
  have hPullFlat : ∀ i, _root_.Flat.{u} X.sheaf
      ((((pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).X i) := by
    intro i
    exact schemeModulePullbackFlatTerms f (P.X i) (hPflat i)
  constructor
  · exact ⟨hPullK, hPullFlat⟩
  · intro g hg
    exact schemeModulePullbackQuasiIso f P Q hPflat hQflat hPK hQK g hg

end AlgebraicGeometry.Scheme.Modules
