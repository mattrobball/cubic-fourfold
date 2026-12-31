module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_miss
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_reindex

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
open MonoidalCategory Opposite

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)


/-- The actual scalar on the changed stack has weight `emb j` at the common
parameter. Both occurrences of the sign in the embedding convention cancel. -/
theorem bigJFixed_isogeny_scalar
    (z : Over.mk (𝟙 SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X)
    (τ : Torus ⟶ Torus) (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) :
    let wt := fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    (∀ i, τ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (wt i) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (wt (emb i))) →
    ∀ {Q F : StackOver SpecC} (w : StackOver.Hom Q F) (j : Fin 1 →₀ ℤ),
    let t := ((z ≫ (Iso₀).hom.hom.hom) ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom
    dmMonomialEndo (w.left.vcomp (F.toBase.vcomp (schemeStackMap t.left))) (fun i => j i) =
      dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) (fun i => emb j i) := by
  intro wt h Q F w j t
  have hw : w.left.vcomp (F.toBase.vcomp (schemeStackMap t.left)) = Q.toBase.vcomp (schemeStackMap t.left) :=
    (Category.assoc (obj := StackInGroupoids.{0}) w.left F.toBase (schemeStackMap t.left)).symm.trans
      (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k (schemeStackMap t.left)) (Over.w w))
  rw [hw]
  apply bigJFixed_point_reindex Q.toBase t z
  have down (i : Fin 1 →₀ ℤ) :
      Finsupp.embDomain Equiv.ulift.toEmbedding (-((-1 : ℤ) • wt i)) = -i := by
    rw [neg_smul,one_smul,neg_neg]
    apply Finsupp.ext
    intro k
    change Finsupp.embDomain _ _ (Equiv.ulift.toEmbedding (ULift.up k)) = _
    rw [Finsupp.embDomain_apply_self]
    change Finsupp.embDomain _ _ (Equiv.ulift.symm.toEmbedding k) = _
    rw [Finsupp.embDomain_apply_self]
  have he := bigJFixed_central_miss τ (wt j) (wt (emb j)) (h j) emb h (-1)
  rw [down,down] at he
  have hh := bigJFixed_isogeny_monomial z τ (wt (-j)) (wt (emb (-j))) (h (-j))
  have form (i : Fin 1 →₀ ℤ) : (fun k => wt (-i) ⟨k⟩) = fun k => i k := by
    funext k
    change Finsupp.embDomain _ _ (Equiv.ulift.symm.toEmbedding k) = _
    rw [Finsupp.embDomain_apply_self, neg_neg]
  rw [he,form,form] at hh
  exact hh

end HodgeAtoms.Stack
