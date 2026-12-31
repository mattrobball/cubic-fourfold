module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductQcqs

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Over a quasi-compact and quasi-separated base scheme `T`, if a morphism
`q : F ⟶ h_T` from a presheaf of sets on schemes admits an étale presentation
`π` whose chart morphism `U ⟶ T` is quasi-compact, then `F` admits an étale
presentation `π'` whose chart morphism `U' ⟶ T` is both quasi-compact and
quasi-separated (constructed as the finite coproduct of an affine open cover of
the quasi-compact scheme `π.U`). Note: the original claim that the *same* atlas
chart `π.U ⟶ T` is already quasi-separated (without replacing `π` or assuming
`π.U` is quasi-separated) is false: for `D = Spec k[x_i]` (`i ∈ ℕ`), `F = h_D`,
`T = D`, `q = id`, and `π` the fold étale atlas from `D` with the closed point
`(x_i)` doubled, `q` is separated (hence quasi-separated) and `π.U ⟶ D` is
quasi-compact, but the diagonal preimage of the affine open `U₁ ×_D U₂ ≅ D` is
`D \ {(x_i)} = ⋃ i, D(x_i)`, which is not quasi-compact. Step of
`generic_chart_pullback_finite_after_shrink`. -/
@[blueprint "def.stack_layer.quasi_separated_atlas"]
theorem quasiSeparated_atlas {F : SchemePresheaf.{u}} {T : Scheme.{u}}
    [CompactSpace T] [QuasiSeparatedSpace T]
    (q : F ⟶ yoneda.obj T) (π : EtalePresentation F)
    (hqc : QuasiCompact (yoneda.preimage (π.a ≫ q))) :
    ∃ π' : EtalePresentation F,
      QuasiCompact (yoneda.preimage (π'.a ≫ q)) ∧
      QuasiSeparated (yoneda.preimage (π'.a ≫ q)) := by
  classical
  have : QuasiCompact (yoneda.preimage (π.a ≫ q)) := hqc
  have : CompactSpace π.U :=
    QuasiCompact.compactSpace_of_compactSpace (yoneda.preimage (π.a ≫ q))
  let 𝒰 := π.U.affineCover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i : 𝒰.I₀ => Set.range (𝒰.f i))
    (fun i => (𝒰.f i).isOpenEmbedding.isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr ⟨𝒰.idx x, 𝒰.covers x⟩)
  let U' : Scheme.{u} := ∐ fun i : ↥t => 𝒰.X i.1
  let ι' : U' ⟶ π.U := Sigma.desc fun i : ↥t => 𝒰.f i.1
  have : Etale ι' := Stacks.AlgebraicGeometry.etale_sigmaDesc _ fun _ => inferInstance
  have : Surjective ι' := ⟨fun x => by
    obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    refine ⟨(Sigma.ι (fun j : ↥t => 𝒰.X j.1) ⟨i, hi⟩) y, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    simpa [ι'] using hy⟩
  have : CompactSpace U' := Stacks.AlgebraicGeometry.compactSpace_sigmaObj _
  have : QuasiSeparatedSpace U' := Stacks.AlgebraicGeometry.quasiSeparatedSpace_sigmaObj _
  refine ⟨⟨U', yoneda.map ι' ≫ π.a, π.isEtaleAtlas.yoneda_map_comp ι'⟩,
    quasiCompact_of_compactSpace _, QuasiSeparated.of_quasiSeparatedSpace _⟩

end HodgeAtoms.Stack
