module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.extended_rees_coequifibered
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# The deformation to the normal cone

For a quasi-coherent ideal sheaf `I` on a scheme `X`, the deformation space
`D(I) = Spec_X(⨁_{n ∈ ℤ} I^n t^{-n})` (with `I^n = 𝒪_X` for `n ≤ 0`), the relative spectrum over
`X` of the extended Rees algebra `𝒪_X[t, I t⁻¹]`, with its morphism to the affine line `𝔸¹_X`
given by the parameter `t` (Fulton, Intersection Theory, 5.1). Its fibre over `t = 0` is the
normal cone of `I` (`def.chow.deformation_special_fibre`).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/DeformationNormalCone/DeformationSpace.lean, Apache-2.0.
Modified: the relative spectrum is Mathlib's relative gluing over the small affine Zariski site
(as for the project's normal cone), and the parameter is Fulton's `t`, not `t⁻¹`.
-/

@[expose] public section

universe u

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Limits Opposite

variable {X : Scheme.{u}}

/-- The ring map `ℤ[T] → 𝒪_X(W)[t, I(W) t⁻¹]` sending `T` to the parameter `t`. -/
noncomputable def Scheme.IdealSheafData.extReesParam (I : X.IdealSheafData)
    (W : X.AffineZariskiSite) :
    CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)) ⟶
      (Scheme.IdealSheafData.extReesPresheaf I).obj (op W) :=
  CommRingCat.ofHom (MvPolynomial.eval₂Hom
    ((algebraMap ℤ _).comp ULift.ringEquiv.toRingHom)
    fun _ => ⟨LaurentPolynomial.T 1, fun m => by
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h; simp
      · exact Ideal.zero_mem _⟩)

/-- The deformation to the normal cone of a quasi-coherent ideal sheaf `I` on `X`: the relative
spectrum over `X` of the extended Rees algebra `𝒪_X[t, I t⁻¹] = ⨁_{n ∈ ℤ} I^n t^{-n}`
(with `I^n = 𝒪_X` for `n ≤ 0`), glued from `Spec 𝒪_X(W)[t, I(W) t⁻¹]` over the affine opens `W`
of `X`, as a scheme over the affine line `𝔸¹_X`: the map to `X` is the structure map of the
relative spectrum and the coordinate is the parameter `t`. -/
@[blueprint "def.chow.deformation_space"]
noncomputable def Scheme.IdealSheafData.deformationSpace (I : X.IdealSheafData) :
    Over 𝔸(PUnit.{u + 1}; X) :=
  let d := Scheme.AffineZariskiSite.relativeGluingData
    (private_decl% (Scheme.IdealSheafData.extReesStructureMap_coequifibered I))
  haveI : (d.functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..
  let param : d.glued ⟶ Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))) :=
    colimit.desc d.functor
      { pt := Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))
        ι :=
          { app := fun W => Spec.map (Scheme.IdealSheafData.extReesParam I W)
            naturality := fun W V h => by
              refine Eq.trans ?_ (Category.comp_id _).symm
              change Spec.map ((Scheme.IdealSheafData.extReesPresheaf I).map h.op) ≫
                Spec.map (Scheme.IdealSheafData.extReesParam I V) =
                  Spec.map (Scheme.IdealSheafData.extReesParam I W)
              rw [← Spec.map_comp]
              congr 1
              refine AffineSpace.of_mvPolynomial_int_ext fun i => Subtype.ext ?_
              simp only [Scheme.IdealSheafData.extReesParam,
                Scheme.IdealSheafData.extReesPresheaf, CommRingCat.hom_comp,
                CommRingCat.hom_ofHom]
              erw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
              change AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single 1 1) =
                AddMonoidAlgebra.single 1 1
              rw [AddMonoidAlgebra.mapRingHom_single, map_one] } }
  Over.mk (pullback.lift d.toBase param (terminal.hom_ext _ _))

end HodgeAtoms
