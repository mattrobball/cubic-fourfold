module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_transport_q

open AlgebraicGeometry CategoryTheory
open Opposite
open scoped TensorProduct

public section

namespace HodgeAtoms

section
variable {R : Type} [CommRing R]

/-- Extension from pure tensors through a pullback of sections. Let `q' : Y' ⟶ X`,
`m' : T' ⟶ Y'`, `φ2` a map out of `(m' ≫ q')^*E`, `W' ≤ m'⁻¹ V'`. If `k` and `g` are
additive maps out of `A ⊗[R] B`, `k` landing in the sections of `q'^*E` over `V'`,
and the composite "pull back `k t` along `m'` to `W'`, identify with `(m' ≫ q')^*E`,
apply `φ2`" agrees with `g` on pure tensors, then it agrees with `g` everywhere. -/
private theorem normalizedAffineTensorExt
    {X Y' T' : Scheme} (q' : Y' ⟶ X) (m' : T' ⟶ Y') (E : X.Modules) {P2 : T'.Modules}
    (φ2 : (Scheme.Modules.pullback (m' ≫ q')).obj E ⟶ P2) (V' : Y'.Opens) (W' : T'.Opens)
    (hWm' : W' ≤ m' ⁻¹ᵁ V')
    {A B : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (k : A ⊗[R] B → ↑(((Scheme.Modules.pullback q').obj E).val.obj (op V')))
    (hk : ∀ x y, k (x + y) = k x + k y)
    (g : A ⊗[R] B → Γ(P2, W')) (hg : ∀ x y, g (x + y) = g x + g y)
    (hp : ∀ (a : A) (b : B), φ2.app W' (((Scheme.Modules.pullbackComp m' q').hom.app E).app W'
        (m'.pullbackSectionsLE ((Scheme.Modules.pullback q').obj E) V' W' hWm'
          (k (a ⊗ₜ[R] b)))) = g (a ⊗ₜ[R] b)) :
    ∀ t, φ2.app W' (((Scheme.Modules.pullbackComp m' q').hom.app E).app W'
        (m'.pullbackSectionsLE ((Scheme.Modules.pullback q').obj E) V' W' hWm' (k t))) =
      g t := by
  have bridge : ∀ (a b : ↑(((Scheme.Modules.pullback q').obj E).val.obj (op V'))),
      (a + b : ↑(((Scheme.Modules.pullback q').obj E).val.obj (op V'))) =
        ((a : Γ((Scheme.Modules.pullback q').obj E, V')) +
          (b : Γ((Scheme.Modules.pullback q').obj E, V')) :
          Γ((Scheme.Modules.pullback q').obj E, V')) :=
    fun _ _ => rfl
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact hp a b
  | add x y hx hy =>
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hx hy).trans (hg x y).symm)
    exact (congrArg (fun z : Γ((Scheme.Modules.pullback q').obj E, V') =>
        φ2.app W' (((Scheme.Modules.pullbackComp m' q').hom.app E).app W'
          (m'.pullbackSectionsLE ((Scheme.Modules.pullback q').obj E) V' W' hWm' z)))
        ((hk x y).trans (bridge (k x) (k y)))).trans
      ((congrArg (fun z => φ2.app W' (((Scheme.Modules.pullbackComp m' q').hom.app E).app W'
        z)) (map_add _ _ _)).trans
        ((congrArg (fun z => φ2.app W' z) (map_add _ _ _)).trans (map_add _ _ _)))

/-- Section computation on the multiplication side: for `m' ≫ q' = r' ≫ q'`, pulling
`c • q'^* s` back along `m'` to `W'` and identifying along `m' ≫ q' = r' ≫ q'` gives the
`m'`-pullback of the scalar `c` times the `(r' ≫ q')`-pullback of `s`. -/
private theorem normalizedAffineSectionM
    {X Y' T' : Scheme} (E : X.Modules) (q' : Y' ⟶ X) (m' r' : T' ⟶ Y')
    (hmq' : m' ≫ q' = r' ≫ q')
    (U' : X.Opens) (W' : T'.Opens) (hWm' : W' ≤ m' ⁻¹ᵁ (q' ⁻¹ᵁ U'))
    (hWr' : W' ≤ (r' ≫ q') ⁻¹ᵁ U') (c : Γ(Y', q' ⁻¹ᵁ U')) (s : Γ(E, U')) :
    ((Scheme.Modules.pullbackCongr hmq').hom.app E).app W'
      (((Scheme.Modules.pullbackComp m' q').hom.app E).app W'
        (m'.pullbackSectionsLE ((Scheme.Modules.pullback q').obj E) (q' ⁻¹ᵁ U') W' hWm'
          (c • q'.pullbackSections E U' s))) =
      (m'.appLE (q' ⁻¹ᵁ U') W' hWm').hom c •
        (r' ≫ q').pullbackSectionsLE E U' W' hWr' s := by
  have h0 : q'.pullbackSections E U' s = q'.pullbackSectionsLE E U' (q' ⁻¹ᵁ U') le_rfl s :=
    (Scheme.Hom.pullbackSectionsLE_self q' E U' s).symm
  have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom q' E U' m' (q' ⁻¹ᵁ U') le_rfl hWm' s
  have h2 := Scheme.Hom.pullbackSectionsLE_congr (m' ≫ q') E U' W' hWm' hmq' s
  have hsec : ((Scheme.Modules.pullbackCongr hmq').hom.app E).app W'
      (((Scheme.Modules.pullbackComp m' q').hom.app E).app W'
        (m'.pullbackSectionsLE ((Scheme.Modules.pullback q').obj E) (q' ⁻¹ᵁ U') W' hWm'
          (q'.pullbackSections E U' s))) =
      (r' ≫ q').pullbackSectionsLE E U' W' hWr' s :=
    (congrArg (fun τ => ((Scheme.Modules.pullbackCongr hmq').hom.app E).app W'
      (((Scheme.Modules.pullbackComp m' q').hom.app E).app W'
        (m'.pullbackSectionsLE ((Scheme.Modules.pullback q').obj E) (q' ⁻¹ᵁ U') W' hWm'
          τ))) h0).trans
      ((congrArg (fun y => ((Scheme.Modules.pullbackCongr hmq').hom.app E).app W' y)
        h1).trans h2)
  exact (congrArg (fun y => ((Scheme.Modules.pullbackCongr hmq').hom.app E).app W'
    (((Scheme.Modules.pullbackComp m' q').hom.app E).app W' y)) (map_smulₛₗ _ _ _)).trans
    ((congrArg (fun y => ((Scheme.Modules.pullbackCongr hmq').hom.app E).app W' y)
      (Scheme.Modules.Hom.app_smul _ _ _)).trans
      ((Scheme.Modules.Hom.app_smul _ _ _).trans
        (congrArg (fun y => (m'.appLE (q' ⁻¹ᵁ U') W' hWm').hom c • y) hsec)))

/-- Section computation on the successive-action side: for `b' ≫ q' = r' ≫ q'` and an
endomorphism `Λ'` of `q'^*E`, the `b'`-pullback of `c • q'^* u`, identified along
`b' ≫ q' = r' ≫ q'` and then hit by the `r'`-pullback of `Λ'`, is the `b'`-pullback of
`c` times the `r'`-pullback of `Λ' (q'^* u)`. -/
private theorem normalizedAffineSectionE
    {X Y' T' : Scheme} (E : X.Modules) (q' : Y' ⟶ X) (b' r' : T' ⟶ Y')
    (hbq' : b' ≫ q' = r' ≫ q')
    (Λ' : (Scheme.Modules.pullback q').obj E ⟶ (Scheme.Modules.pullback q').obj E)
    (U' : X.Opens) (W' : T'.Opens) (hWb' : W' ≤ b' ⁻¹ᵁ (q' ⁻¹ᵁ U'))
    (hWr' : W' ≤ r' ⁻¹ᵁ (q' ⁻¹ᵁ U')) (c : Γ(Y', q' ⁻¹ᵁ U')) (u : Γ(E, U')) :
    ((Scheme.Modules.pullbackCongr hbq').hom.app E ≫
        (Scheme.Modules.pullbackComp r' q').inv.app E ≫
        (Scheme.Modules.pullback r').map Λ' ≫
        (Scheme.Modules.pullbackComp r' q').hom.app E).app W'
      (((Scheme.Modules.pullbackComp b' q').hom.app E).app W'
        (b'.pullbackSectionsLE ((Scheme.Modules.pullback q').obj E) (q' ⁻¹ᵁ U') W' hWb'
          (c • q'.pullbackSections E U' u))) =
      (b'.appLE (q' ⁻¹ᵁ U') W' hWb').hom c •
        ((Scheme.Modules.pullbackComp r' q').hom.app E).app W'
          (r'.pullbackSectionsLE ((Scheme.Modules.pullback q').obj E) (q' ⁻¹ᵁ U') W' hWr'
            (Λ'.app (q' ⁻¹ᵁ U') (q'.pullbackSections E U' u))) := by
  exact (congrArg (fun y => ((Scheme.Modules.pullbackCongr hbq').hom.app E ≫
        (Scheme.Modules.pullbackComp r' q').inv.app E ≫
        (Scheme.Modules.pullback r').map Λ' ≫
        (Scheme.Modules.pullbackComp r' q').hom.app E).app W'
      (((Scheme.Modules.pullbackComp b' q').hom.app E).app W' y)) (map_smulₛₗ _ _ _)).trans
    ((congrArg (fun y => ((Scheme.Modules.pullbackCongr hbq').hom.app E ≫
        (Scheme.Modules.pullbackComp r' q').inv.app E ≫
        (Scheme.Modules.pullback r').map Λ' ≫
        (Scheme.Modules.pullbackComp r' q').hom.app E).app W' y)
      (Scheme.Modules.Hom.app_smul _ _ _)).trans
      ((Scheme.Modules.Hom.app_smul _ _ _).trans
        (congrArg (fun y => (b'.appLE (q' ⁻¹ᵁ U') W' hWb').hom c • y)
          (normalizedAffineTransportQ q' b' r' E Λ' U' hbq' hWb' hWr' u))))

/-- Assembly of the coassociativity of the coaction from section identities. Let
`q : Y ⟶ X`, `m, b, r : T ⟶ Y` with `m ≫ q = r ≫ q` and `b ≫ q = r ≫ q`, `Λ` an
endomorphism of `q^*E`, `U` open in `X` and `W` open in `T` inside the `m`-, `b`- and
`r`-preimages of `q⁻¹ U`. Let `H` be an `R`-coalgebra, `κ : E(U) ⊗ H ≃ (q^*E)(q⁻¹ U)` with
`κ (s ⊗ z) = cY z • q^* s`, and `ρ₀ : E(U) → E(U) ⊗ H` with `κ (ρ₀ s) = Λ (q^* s)`.
Let `Θ` be an injective additive map from `E(U) ⊗ (H ⊗ H)` to the sections of
`(r ≫ q)^*E` over `W` which sends `s ⊗ Δ z` to the `m`-pullback of `cY z` times the
`(r ≫ q)`-pullback of `s`, and `assoc (v ⊗ z)` to the `b`-pullback of `cY z` times the
`r`-pullback of `κ v`. If the cocycle identity holds for `Λ (q^* s)` on `W`, then `ρ₀` is
coassociative: `assoc ∘ (ρ₀ ⊗ id_H) ∘ ρ₀ = (id ⊗ Δ) ∘ ρ₀`. -/
@[blueprint "normalized_affine_coassoc_assembly"]
theorem normalizedAffineCoassocAssembly
    {X Y T : Scheme} (E : X.Modules) (q : Y ⟶ X) (m b r : T ⟶ Y)
    (hmq : m ≫ q = r ≫ q) (hbq : b ≫ q = r ≫ q)
    (Λ : (Scheme.Modules.pullback q).obj E ⟶ (Scheme.Modules.pullback q).obj E)
    (U : X.Opens) (W : T.Opens) (hWm : W ≤ m ⁻¹ᵁ (q ⁻¹ᵁ U)) (hWb : W ≤ b ⁻¹ᵁ (q ⁻¹ᵁ U))
    (hWr : W ≤ r ⁻¹ᵁ (q ⁻¹ᵁ U)) (hWrq : W ≤ (r ≫ q) ⁻¹ᵁ U)
    [Module R ↑(E.val.obj (op U))]
    [Module R ↑(((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U)))]
    {H : Type*} [AddCommMonoid H] [Module R H] [Coalgebra R H]
    (κ : (↑(E.val.obj (op U)) ⊗[R] H) ≃ₗ[R]
      ↑(((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))))
    (cY : H → Γ(Y, q ⁻¹ᵁ U))
    (hκ : ∀ (s : ↑(E.val.obj (op U))) (z : H),
      κ (s ⊗ₜ[R] z) = cY z • q.pullbackSections E U s)
    (ρ₀ : ↑(E.val.obj (op U)) →ₗ[R] ↑(E.val.obj (op U)) ⊗[R] H)
    (hρ : ∀ s : ↑(E.val.obj (op U)),
      κ (ρ₀ s) = Λ.app (q ⁻¹ᵁ U) (q.pullbackSections E U s))
    (Θfun : ↑(E.val.obj (op U)) ⊗[R] (H ⊗[R] H) →
      Γ((Scheme.Modules.pullback (r ≫ q)).obj E, W))
    (hΘinj : Function.Injective Θfun)
    (hΘadd : ∀ x y, Θfun (x + y) = Θfun x + Θfun y)
    (hΘΔ : ∀ (s : ↑(E.val.obj (op U))) (z : H),
      Θfun (s ⊗ₜ[R] Coalgebra.comul z) =
        (m.appLE (q ⁻¹ᵁ U) W hWm).hom (cY z) • (r ≫ q).pullbackSectionsLE E U W hWrq s)
    (hΘassoc : ∀ (v : ↑(E.val.obj (op U)) ⊗[R] H) (z : H),
      Θfun (TensorProduct.assoc R ↑(E.val.obj (op U)) H H (v ⊗ₜ[R] z)) =
        (b.appLE (q ⁻¹ᵁ U) W hWb).hom (cY z) •
          ((Scheme.Modules.pullbackComp r q).hom.app E).app W
            (r.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWr (κ v)))
    (hcoc : ∀ s : ↑(E.val.obj (op U)),
      ((Scheme.Modules.pullbackCongr hmq).hom.app E).app W
        (((Scheme.Modules.pullbackComp m q).hom.app E).app W
          (m.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWm
            (Λ.app (q ⁻¹ᵁ U) (q.pullbackSections E U s)))) =
      ((Scheme.Modules.pullbackCongr hbq).hom.app E ≫
          (Scheme.Modules.pullbackComp r q).inv.app E ≫ (Scheme.Modules.pullback r).map Λ ≫
          (Scheme.Modules.pullbackComp r q).hom.app E).app W
        (((Scheme.Modules.pullbackComp b q).hom.app E).app W
          (b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWb
            (Λ.app (q ⁻¹ᵁ U) (q.pullbackSections E U s))))) :
    TensorProduct.assoc R ↑(E.val.obj (op U)) H H ∘ₗ ρ₀.rTensor H ∘ₗ ρ₀ =
      TensorProduct.map LinearMap.id Coalgebra.comul ∘ₗ ρ₀ := by
  have hpM : ∀ (s : ↑(E.val.obj (op U))) (z : H),
      ((Scheme.Modules.pullbackCongr hmq).hom.app E).app W
        (((Scheme.Modules.pullbackComp m q).hom.app E).app W
          (m.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWm
            (κ (s ⊗ₜ[R] z)))) =
        Θfun (TensorProduct.map LinearMap.id Coalgebra.comul (s ⊗ₜ[R] z)) := by
    intro s z
    calc ((Scheme.Modules.pullbackCongr hmq).hom.app E).app W
          (((Scheme.Modules.pullbackComp m q).hom.app E).app W
            (m.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWm
              (κ (s ⊗ₜ[R] z))))
        = ((Scheme.Modules.pullbackCongr hmq).hom.app E).app W
            (((Scheme.Modules.pullbackComp m q).hom.app E).app W
              (m.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWm
                (cY z • q.pullbackSections E U s))) :=
          congrArg (fun t => ((Scheme.Modules.pullbackCongr hmq).hom.app E).app W
            (((Scheme.Modules.pullbackComp m q).hom.app E).app W
              (m.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWm t)))
            (hκ s z)
      _ = (m.appLE (q ⁻¹ᵁ U) W hWm).hom (cY z) • (r ≫ q).pullbackSectionsLE E U W hWrq s :=
          normalizedAffineSectionM E q m r hmq U W hWm hWrq (cY z) s
      _ = Θfun (s ⊗ₜ[R] Coalgebra.comul z) := (hΘΔ s z).symm
      _ = Θfun (TensorProduct.map LinearMap.id Coalgebra.comul (s ⊗ₜ[R] z)) :=
          congrArg Θfun (TensorProduct.map_tmul LinearMap.id Coalgebra.comul s z).symm
  have hsecMmap := normalizedAffineTensorExt q m E (A := ↑(E.val.obj (op U))) (B := H)
    ((Scheme.Modules.pullbackCongr hmq).hom.app E) (q ⁻¹ᵁ U) W hWm (fun t : ↑(E.val.obj (op U)) ⊗[R] H => κ t)
    (fun x y => map_add κ x y)
    (fun t => Θfun (TensorProduct.map LinearMap.id Coalgebra.comul t))
    (fun x y => (congrArg Θfun (map_add _ x y)).trans (hΘadd _ _)) hpM
  have hpE : ∀ (u : ↑(E.val.obj (op U))) (z : H),
      ((Scheme.Modules.pullbackCongr hbq).hom.app E ≫
          (Scheme.Modules.pullbackComp r q).inv.app E ≫ (Scheme.Modules.pullback r).map Λ ≫
          (Scheme.Modules.pullbackComp r q).hom.app E).app W
        (((Scheme.Modules.pullbackComp b q).hom.app E).app W
          (b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWb
            (κ (u ⊗ₜ[R] z)))) =
        Θfun (TensorProduct.assoc R ↑(E.val.obj (op U)) H H (ρ₀.rTensor H (u ⊗ₜ[R] z))) := by
    intro u z
    calc ((Scheme.Modules.pullbackCongr hbq).hom.app E ≫
          (Scheme.Modules.pullbackComp r q).inv.app E ≫ (Scheme.Modules.pullback r).map Λ ≫
          (Scheme.Modules.pullbackComp r q).hom.app E).app W
          (((Scheme.Modules.pullbackComp b q).hom.app E).app W
            (b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWb
              (κ (u ⊗ₜ[R] z))))
        = ((Scheme.Modules.pullbackCongr hbq).hom.app E ≫
            (Scheme.Modules.pullbackComp r q).inv.app E ≫ (Scheme.Modules.pullback r).map Λ ≫
            (Scheme.Modules.pullbackComp r q).hom.app E).app W
            (((Scheme.Modules.pullbackComp b q).hom.app E).app W
              (b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWb
                (cY z • q.pullbackSections E U u))) :=
          congrArg (fun τ => ((Scheme.Modules.pullbackCongr hbq).hom.app E ≫
            (Scheme.Modules.pullbackComp r q).inv.app E ≫ (Scheme.Modules.pullback r).map Λ ≫
            (Scheme.Modules.pullbackComp r q).hom.app E).app W
              (((Scheme.Modules.pullbackComp b q).hom.app E).app W
                (b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWb τ)))
            (hκ u z)
      _ = (b.appLE (q ⁻¹ᵁ U) W hWb).hom (cY z) •
            ((Scheme.Modules.pullbackComp r q).hom.app E).app W
              (r.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWr
                (Λ.app (q ⁻¹ᵁ U) (q.pullbackSections E U u))) :=
          normalizedAffineSectionE E q b r hbq Λ U W hWb hWr (cY z) u
      _ = (b.appLE (q ⁻¹ᵁ U) W hWb).hom (cY z) •
            ((Scheme.Modules.pullbackComp r q).hom.app E).app W
              (r.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWr
                (κ (ρ₀ u))) := by
          rw [hρ u]
      _ = Θfun (TensorProduct.assoc R ↑(E.val.obj (op U)) H H (ρ₀ u ⊗ₜ[R] z)) :=
          (hΘassoc _ z).symm
      _ = Θfun (TensorProduct.assoc R ↑(E.val.obj (op U)) H H (ρ₀.rTensor H (u ⊗ₜ[R] z))) :=
          congrArg (fun t => Θfun (TensorProduct.assoc R ↑(E.val.obj (op U)) H H t))
            (LinearMap.rTensor_tmul H ρ₀ z u).symm
  have hsecEmap := normalizedAffineTensorExt q b E (A := ↑(E.val.obj (op U))) (B := H)
    ((Scheme.Modules.pullbackCongr hbq).hom.app E ≫
      (Scheme.Modules.pullbackComp r q).inv.app E ≫ (Scheme.Modules.pullback r).map Λ ≫
      (Scheme.Modules.pullbackComp r q).hom.app E)
    (q ⁻¹ᵁ U) W hWb (fun t : ↑(E.val.obj (op U)) ⊗[R] H => κ t) (fun x y => map_add κ x y)
    (fun t => Θfun (TensorProduct.assoc R ↑(E.val.obj (op U)) H H (ρ₀.rTensor H t)))
    (fun x y => (congrArg Θfun ((congrArg (TensorProduct.assoc R ↑(E.val.obj (op U)) H H)
      (map_add (ρ₀.rTensor H) x y)).trans (map_add _ _ _))).trans (hΘadd _ _)) hpE
  apply LinearMap.ext
  intro s
  apply hΘinj
  have hc : ((Scheme.Modules.pullbackCongr hmq).hom.app E).app W
        (((Scheme.Modules.pullbackComp m q).hom.app E).app W
          (m.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWm
            (κ (ρ₀ s)))) =
      ((Scheme.Modules.pullbackCongr hbq).hom.app E ≫
          (Scheme.Modules.pullbackComp r q).inv.app E ≫ (Scheme.Modules.pullback r).map Λ ≫
          (Scheme.Modules.pullbackComp r q).hom.app E).app W
        (((Scheme.Modules.pullbackComp b q).hom.app E).app W
          (b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWb
            (κ (ρ₀ s)))) := by
    rw [hρ s]
    exact hcoc s
  exact (hsecEmap (ρ₀ s)).symm.trans (hc.symm.trans (hsecMmap (ρ₀ s)))

end

end HodgeAtoms
