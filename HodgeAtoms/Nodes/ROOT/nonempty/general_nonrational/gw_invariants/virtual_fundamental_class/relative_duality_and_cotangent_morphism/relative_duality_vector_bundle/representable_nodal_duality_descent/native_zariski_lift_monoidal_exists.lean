module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftUnitCanonical

public noncomputable section

open AlgebraicGeometry

namespace HodgeAtoms

/-- Every scheme in universe `0` admits a canonical strong monoidal structure on its
native Zariski derived lift functor. -/
@[blueprint "native_zariski_lift_monoidal_exists"]
theorem nativeZariskiLiftMonoidal_exists (T : Scheme.{0}) :
    ∃ m : NativeZariskiLiftMonoidal T, IsCanonicalNativeZariskiLiftMonoidal T m :=
  ⟨NativeZariskiLiftAssembly.descendedMonoidal T,
    (isCanonicalNativeZariskiLiftMonoidal_iff T _).mpr
      ⟨NativeZariskiLiftAssembly.descendedMonoidal_canonicalUnit T,
        NativeZariskiLiftAssembly.descendedMonoidal_canonicalTensor T⟩⟩

end HodgeAtoms
