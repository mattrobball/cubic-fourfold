module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point

@[expose] public section
namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

universe u

/-- `E` has a local presentation over the scheme chart `(V, v)`: a pair `(P, ι)` with `P` a
two-term complex of `O_{V_et}`-modules, zero outside degrees `-1` and `0`, finite locally free
in those degrees, and `ι` an isomorphism `P ≅ E|_V` in `D(O_{V_et})`. -/
def HasLocalPresentation {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (E : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    {V : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack V) X) : Prop :=
  ∃ (hVi : IsDeligneMumford (schemeStack V))
    (_ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor))))
    (P : CochainComplex (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor))) ℤ),
    (∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n)) ∧
    (∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) (P.X n)) ∧
    Nonempty ((dmStackDerivedPullback v hX hVi).1 E ≅
      (DerivedCategory.Q (C := SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))).obj P)

/-- A complex `E` in `D(O_X)` for a Deligne–Mumford stack `X` is perfect of amplitude
contained in `[-1, 0]` if there is a jointly surjective family of scheme charts `(V_i, v_i)`
over each of which `E|_V` is isomorphic in `D(O_{V_et})` to `P^et` for a two-term complex
`P = [P^{-1} → P^0]` of finite locally free `O_V`-modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex"]
def PerfectAmplitudeComplex (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (E : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) : Prop :=
  ∃ (ι : Type u) (V : ι → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X),
    (∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i)) ∧
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : ι) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x) ∧
    (∀ i, HasLocalPresentation hX E (v i))

end HodgeAtoms
