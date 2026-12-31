module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.Flat
public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap
public import Mathlib.LinearAlgebra.Matrix.Dual

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

variable {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)

local notation "𝐈" => Ideal.ofList (List.ofFn f)
local notation "𝐁" => A ⧸ Ideal.ofList (List.ofFn f)

/-- A family of affine Koszul top-degree isomorphisms for `f : Fin c → A`, with `I = (f)` and
`B = A/I`: for every invertible `A`-module `L` and invertible `B`-module `P`, an `A`-linear
isomorphism `Ext^c_A(P, L) ≃ (Hom_B(P, B) ⊗[B] Hom_B(⋀^c (I/I²), B)) ⊗[A] L`, which sends the
class of the top Koszul cocycle `e₁* ∧ ⋯ ∧ e_c* ⊗ l` to `1 ⊗ (h₁ ∧ ⋯ ∧ h_c)* ⊗ l` when `P = B`,
for every weakly regular generating sequence `h` of `I` of length `c`; any two such sequences
have a Koszul comparison lifting the identity of `A/I`; and the isomorphism is natural in
`B`-linear isomorphisms of `P` and `A`-linear isomorphisms of `L`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family"]
structure KoszulTopExtFamily where
  /-- The isomorphism for each invertible `L` and `P`. -/
  toFun : ∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
      (P : Type u) [AddCommGroup P] [Module 𝐁 P] [Module A P] [IsScalarTower A 𝐁 P]
      [Module.Invertible 𝐁 P],
      let HB := (P →ₗ[𝐁] 𝐁) ⊗[𝐁] ((⋀[𝐁]^c (𝐈).Cotangent) →ₗ[𝐁] 𝐁)
      letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk 𝐈)
      Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c ≃ₗ[A] (HB ⊗[A] L)
  /-- The top Koszul cocycle formula, for every weakly regular generating sequence. -/
  koszul_formula :
      let E := Fin c → A
      let topS : Set.powersetCard (Fin c) c :=
        ⟨Finset.univ, by
          rw [Set.powersetCard.mem_iff]
          simp [Finset.card_univ, Fintype.card_fin]⟩
      (∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
          (h : Fin c → A)
          (_hw : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn h))
          (hI : Ideal.ofList (List.ofFn h) = 𝐈),
          ∃ bh : Module.Basis (Fin c) 𝐁 (𝐈).Cotangent,
            (∀ i, bh i = (𝐈).toCotangent ⟨h i, by
              have hmem : h i ∈ Ideal.ofList (List.ofFn h) := by
                apply Ideal.subset_span
                change h i ∈ List.ofFn h
                rw [List.mem_ofFn']
                exact ⟨i, rfl⟩
              rwa [hI] at hmem⟩) ∧
            let φh : Module.Dual A E := dotProductEquiv A (Fin c) h
            let Z := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φh)))
            let Y := ModuleCat.of A L
            ∃ (eIJ : (A ⧸ Ideal.span (Set.range φh)) ≃ₗ[A] 𝐁)
              (res : ProjectiveResolution Z) (isoK : res.complex ≅ TauCeti.koszulComplex φh),
              (∀ a, eIJ (Ideal.Quotient.mk (Ideal.span (Set.range φh)) a) =
                  Ideal.Quotient.mk 𝐈 a) ∧
              res.π = isoK.hom ≫ koszulAugmentationChainMap A E φh ∧
              (∀ l : L,
                res.complex.d (c + 1) c ≫
                  (isoK.hom.f c ≫ ModuleCat.ofHom
                    (LinearMap.smulRight
                      (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0) ∧
              (∀ (l : L)
                (hf0 : res.complex.d (c + 1) c ≫
                    (isoK.hom.f c ≫ ModuleCat.ofHom
                      (LinearMap.smulRight
                        (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0),
                let HB := (𝐁 →ₗ[𝐁] 𝐁) ⊗[𝐁] ((⋀[𝐁]^c (𝐈).Cotangent) →ₗ[𝐁] 𝐁)
                letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk 𝐈)
                (toFun L 𝐁)
                    (Abelian.Ext.precompOfLinear
                      (Abelian.Ext.mk₀ (ModuleCat.ofHom
                        ((ULift.moduleEquiv (R := A)
                            (M := A ⧸ Ideal.span (Set.range φh))).symm.toLinearMap.comp
                          eIJ.symm.toLinearMap)))
                      A Y (zero_add c)
                      (res.extMk
                        (isoK.hom.f c ≫ ModuleCat.ofHom
                          (LinearMap.smulRight
                            (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
                        (c + 1) rfl hf0)) =
                  ((LinearMap.id : 𝐁 →ₗ[𝐁] 𝐁) ⊗ₜ[𝐁]
                    (exteriorPower.ιMultiDual 𝐁 c bh topS)) ⊗ₜ[A] l))
  /-- The Koszul comparison between two generating sequences, lifting the identity of `A/I`. -/
  koszul_comparison :
      let E := Fin c → A
      (∀ (h h' : Fin c → A)
          (_hw : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn h))
          (_hw' : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn h'))
          (_hI : Ideal.ofList (List.ofFn h) = 𝐈)
          (_hI' : Ideal.ofList (List.ofFn h') = 𝐈),
          ∃ (u : E →ₗ[A] E)
            (heq : (dotProductEquiv A (Fin c) h').comp u = dotProductEquiv A (Fin c) h)
            (q : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))) →ₗ[A]
              (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h')))),
            (∀ a, q (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a) ∧
            (∀ x : ExteriorAlgebra.exteriorPower A 0 E,
              q (ULift.down
                  (((koszulAugmentationChainMap A E (dotProductEquiv A (Fin c) h)).f 0) x)) =
                ULift.down
                  (((koszulAugmentationChainMap A E (dotProductEquiv A (Fin c) h')).f 0)
                    (((TauCeti.koszulComplex.map u heq).f 0) x))))
  /-- Naturality in `B`-linear isomorphisms of `P`. -/
  natural_module :
      (∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
          (P : Type u) [AddCommGroup P] [Module 𝐁 P] [Module A P] [IsScalarTower A 𝐁 P]
          [Module.Invertible 𝐁 P]
          (P' : Type u) [AddCommGroup P'] [Module 𝐁 P'] [Module A P'] [IsScalarTower A 𝐁 P']
          [Module.Invertible 𝐁 P']
          (e : P ≃ₗ[𝐁] P'),
          let HBp := (P →ₗ[𝐁] 𝐁) ⊗[𝐁] ((⋀[𝐁]^c (𝐈).Cotangent) →ₗ[𝐁] 𝐁)
          let HBp' := (P' →ₗ[𝐁] 𝐁) ⊗[𝐁] ((⋀[𝐁]^c (𝐈).Cotangent) →ₗ[𝐁] 𝐁)
          letI : Module A HBp := Module.compHom HBp (Ideal.Quotient.mk 𝐈)
          letI : Module A HBp' := Module.compHom HBp' (Ideal.Quotient.mk 𝐈)
          let homMap : (P' →ₗ[𝐁] 𝐁) →ₗ[𝐁] (P →ₗ[𝐁] 𝐁) :=
            LinearMap.lcomp 𝐁 𝐁 e.toLinearMap
          let mid : HBp' →ₗ[𝐁] HBp :=
            TensorProduct.map homMap (LinearMap.id : ((⋀[𝐁]^c (𝐈).Cotangent) →ₗ[𝐁] 𝐁) →ₗ[𝐁]
              ((⋀[𝐁]^c (𝐈).Cotangent) →ₗ[𝐁] 𝐁))
          let midA : HBp' →ₗ[A] HBp :=
            @LinearMap.restrictScalars A 𝐁 _ _ _ _ _ _ _ _ _ _
              ⟨fun g a x => g.map_smul (Ideal.Quotient.mk 𝐈 a) x⟩ mid
          ∀ x : Abelian.Ext (ModuleCat.of A P') (ModuleCat.of A L) c,
            TensorProduct.map midA (LinearMap.id : L →ₗ[A] L) ((toFun L P') x) =
              (toFun L P)
                (Abelian.Ext.precompOfLinear
                  (Abelian.Ext.mk₀ (ModuleCat.ofHom (e.toLinearMap.restrictScalars A)))
                  A (ModuleCat.of A L) (zero_add c) x))
  /-- Naturality in `A`-linear isomorphisms of `L`. -/
  natural_line :
      (∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
          (L' : Type u) [AddCommGroup L'] [Module A L'] [Module.Invertible A L']
          (P : Type u) [AddCommGroup P] [Module 𝐁 P] [Module A P] [IsScalarTower A 𝐁 P]
          [Module.Invertible 𝐁 P]
          (ψ : L ≃ₗ[A] L'),
          let HB := (P →ₗ[𝐁] 𝐁) ⊗[𝐁] ((⋀[𝐁]^c (𝐈).Cotangent) →ₗ[𝐁] 𝐁)
          letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk 𝐈)
          ∀ x : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c,
            TensorProduct.map (LinearMap.id : HB →ₗ[A] HB) ψ.toLinearMap ((toFun L P) x) =
              (toFun L' P)
                (Abelian.Ext.postcompOfLinear
                  (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap))
                  A (ModuleCat.of A P) (add_zero c) x))

end HodgeAtoms
