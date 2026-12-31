module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-!
# Maps out of a presheaf with an etale atlas are determined on the atlas

Library material: offer upstream (TauCeti, `AlgebraicSpace/Basic.lean`).

Let `a : h_U ⟶ X` be an etale atlas of a presheaf `X` on schemes and `Y` an fppf sheaf. Two
morphisms of presheaves `f g : X ⟶ Y` with `a ≫ f = a ≫ g` are equal: every section of `X` over a
scheme `T` comes from `U` after the etale surjective (hence fppf) base change of `a` to `T`, and
`Y` is separated for the fppf topology.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms

namespace Stack

universe u

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

/-- Morphisms of presheaves on schemes from a presheaf `X` with an etale atlas `a : h_U ⟶ X` to a
sheaf `Y` for the fppf topology are determined by their composites with `a`. -/
@[blueprint "def.stack_layer.etale_atlas_hom_ext"]
theorem etaleAtlas_hom_ext {X Y : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ X} (ha : EtaleAtlas a) (hY : Presheaf.IsSheaf Scheme.fppfTopology Y)
    {f g : X ⟶ Y} (h : a ≫ f = a ≫ g) : f = g := by
  have hY' : Presieve.IsSheaf Scheme.fppfTopology Y := (isSheaf_iff_isSheaf_of_type _ _).1 hY
  ext ⟨T⟩ x
  let x' : yoneda.obj T ⟶ X := yonedaEquiv.symm x
  let hr := ha.relativelyRepresentable
  let s : hr.pullback x' ⟶ T := hr.snd x'
  have : Etale s := ha.etale_snd x'
  have : Surjective s := ha.surjective_snd x'
  have hS : Sieve.generate (Presieve.singleton s) ∈ Scheme.fppfTopology T :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage s)
  -- the restriction of `x` along `s` comes from the atlas
  have hx : X.map s.op x = a.app _ (yonedaEquiv (hr.fst x')) := by
    have := congrArg yonedaEquiv (hr.w x')
    rw [yonedaEquiv_comp, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply] at this
    exact this.symm
  have e1 := NatTrans.naturality_apply f s.op x
  have e2 := NatTrans.naturality_apply g s.op x
  have e3 : f.app _ (a.app _ (yonedaEquiv (hr.fst x'))) = g.app _ (a.app _ (yonedaEquiv (hr.fst x'))) := by
    simpa using congrFun (congrArg (fun φ => φ.app (op (hr.pullback x'))) h)
      (yonedaEquiv (hr.fst x'))
  have key : Y.map s.op (f.app _ x) = Y.map s.op (g.app _ x) := by
    rw [← e1, ← e2, hx, e3]
  apply (hY' _ hS).isSeparatedFor.ext
  rintro V k ⟨W, l, _, ⟨⟩, rfl⟩
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact congrArg _ key

end Stack

end HodgeAtoms
