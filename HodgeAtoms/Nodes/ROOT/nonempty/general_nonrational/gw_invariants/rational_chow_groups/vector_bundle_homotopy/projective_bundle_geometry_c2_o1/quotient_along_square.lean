module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.quotient_along
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.pullback_comparisons

public section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- A base change identity along `g` gives one for every commutative square over `g`. -/
theorem quotientAlong_square {T U P P' : Scheme.{u}} {π : P ⟶ T} {π' : P' ⟶ U} {A : T.Modules}
    {A' : U.Modules} {O : P.Modules} {O' : P'.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) (q' : (Scheme.Modules.pullback π').obj A' ⟶ O')
    (j : U ⟶ T) (r : (Scheme.Modules.pullback j).obj A ⟶ A')
    (g : P' ⟶ P) (w : g ≫ π = π' ≫ j) (ψ : (Scheme.Modules.pullback g).obj O ≅ O')
    (hψ : quotientAlong q g (π' ≫ j) w ≫ ψ.hom =
      (Scheme.Modules.pullbackComp π' j).inv.app A ≫ (Scheme.Modules.pullback π').map r ≫ q')
    {Y V : Scheme.{u}} {ι : V ⟶ Y} {p : Y ⟶ T} {p' : V ⟶ U} (sq : CommSq ι p' p j)
    (e : Y ⟶ P) (hπ : e ≫ π = p) (e' : V ⟶ P') (hπ' : e' ≫ π' = p') (htw : ι ≫ e = e' ≫ g) :
    ∃ β : (Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback e).obj O) ≅
        (Scheme.Modules.pullback e').obj O',
      (Scheme.Modules.pullback ι).map (quotientAlong q e p hπ) ≫ β.hom =
        (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app A ≫
          (Scheme.Modules.pullback p').map r ≫ quotientAlong q' e' p' hπ' := by
  have w2 : (e' ≫ g) ≫ π = p' ≫ j := by
    rw [Category.assoc, w, ← Category.assoc, hπ']
  obtain ⟨β, hβ⟩ := quotientAlong_comp_baseChange q q' j r g w ψ hψ e' p' hπ' w2
  have h1 := quotientAlong_pullback q ι e p hπ
  refine ⟨(Scheme.Modules.pullbackComp ι e).app _ ≪≫ (Scheme.Modules.pullbackCongr htw).app _ ≪≫ β,
    ?_⟩
  simp only [Iso.trans_hom, Iso.app_hom]
  rw [reassoc_of% h1, reassoc_of% (quotientAlong_map q htw (ι ≫ p)
    (by rw [Category.assoc, hπ])), quotientAlong_base q (e' ≫ g) sq.w, Category.assoc, hβ]
  exact pullbackCompIsoOfCommSq_hom_app_assoc sq A _

/-- A base change identity along `g`, written with the square comparison. -/
theorem quotient_factor_baseChange {T U P P' : Scheme.{u}} {π : P ⟶ T} {π' : P' ⟶ U} {A : T.Modules}
    {A' : U.Modules} {O : P.Modules} {O' : P'.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) (q' : (Scheme.Modules.pullback π').obj A' ⟶ O')
    (j : U ⟶ T) (r : (Scheme.Modules.pullback j).obj A ⟶ A')
    (g : P' ⟶ P) (w : g ≫ π = π' ≫ j) (ψ : (Scheme.Modules.pullback g).obj O ≅ O')
    (hψ : quotientAlong q g (π' ≫ j) w ≫ ψ.hom =
      (Scheme.Modules.pullbackComp π' j).inv.app A ≫ (Scheme.Modules.pullback π').map r ≫ q')
    (sq : CommSq g π' π j) :
    (Scheme.Modules.pullback g).map q ≫ ψ.hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app A ≫
        (Scheme.Modules.pullback π').map r ≫ q' := by
  refine (congrArg (· ≫ ψ.hom) (quotientAlong_unfold q g (π' ≫ j) sq.w).symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hψ))).trans ?_)
  refine Eq.trans ?_ (congrArg (· ≫ _)
    (Scheme.Modules.pullbackCompIsoOfCommSq_hom_app sq A)).symm
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- **Descent of the factorization to an open of the base.** Given base change data along `j` for
the quotient `q` of `A` and for the quotient `s` of `A ⊗ M`, and a factorization of
`δ ≫ (t' ⊗ 𝟙)` through the quotient `s'` over `U`, the pullback of `δ ≫ (t ⊗ 𝟙)` factors through the
pullback of `s`. -/
theorem quotientAlong_factor_over {T U P P' R R' : Scheme.{u}} {π : P ⟶ T} {π' : P' ⟶ U}
    {ρ : R ⟶ T} {ρ' : R' ⟶ U} (j : U ⟶ T) {A M : T.Modules} {O : P.Modules} {O' : P'.Modules}
    {N : R.Modules} {N' : R'.Modules} (q : (Scheme.Modules.pullback π).obj A ⟶ O)
    (q' : (Scheme.Modules.pullback π').obj ((Scheme.Modules.pullback j).obj A) ⟶ O')
    (s : (Scheme.Modules.pullback ρ).obj (A ⊗ M) ⟶ N)
    (s' : (Scheme.Modules.pullback ρ').obj
      ((Scheme.Modules.pullback j).obj A ⊗ (Scheme.Modules.pullback j).obj M) ⟶ N')
    (r : (Scheme.Modules.pullback j).obj A ⟶ (Scheme.Modules.pullback j).obj A) (hr : r = 𝟙 _)
    (g : P' ⟶ P) (w : g ≫ π = π' ≫ j) (ψ : (Scheme.Modules.pullback g).obj O ≅ O')
    (hψ : quotientAlong q g (π' ≫ j) w ≫ ψ.hom =
      (Scheme.Modules.pullbackComp π' j).inv.app A ≫ (Scheme.Modules.pullback π').map r ≫ q')
    (d : (Scheme.Modules.pullback j).obj (A ⊗ M) ⟶
      (Scheme.Modules.pullback j).obj A ⊗ (Scheme.Modules.pullback j).obj M)
    (hd : d = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) A M)
    (k : R' ⟶ R) (wk : k ≫ ρ = ρ' ≫ j) (θ : (Scheme.Modules.pullback k).obj N ≅ N')
    (hθ : quotientAlong s k (ρ' ≫ j) wk ≫ θ.hom =
      (Scheme.Modules.pullbackComp ρ' j).inv.app (A ⊗ M) ≫
        (Scheme.Modules.pullback ρ').map d ≫ s')
    (e : R ⟶ P) (hπ : e ≫ π = ρ) (e' : R' ⟶ P') (hπ' : e' ≫ π' = ρ') (htw : k ≫ e = e' ≫ g)
    [IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback k)
      ((Scheme.Modules.pullback e).obj O) ((Scheme.Modules.pullback ρ).obj M))]
    (h' : N' ⟶ (Scheme.Modules.pullback e').obj O' ⊗
      (Scheme.Modules.pullback ρ').obj ((Scheme.Modules.pullback j).obj M))
    (hh' : s' ≫ h' = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ρ')
        ((Scheme.Modules.pullback j).obj A) ((Scheme.Modules.pullback j).obj M) ≫
      (quotientAlong q' e' ρ' hπ' ⊗ₘ 𝟙 _)) :
    ∃ h, (Scheme.Modules.pullback k).map s ≫ h = (Scheme.Modules.pullback k).map
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ρ) A M ≫
        (quotientAlong q e ρ hπ ⊗ₘ 𝟙 ((Scheme.Modules.pullback ρ).obj M))) := by
  have sq : CommSq k ρ' ρ j := ⟨wk⟩
  subst hd
  obtain ⟨β, hβ⟩ := quotientAlong_square q q' j r g w ψ hψ sq e hπ e' hπ' htw
  obtain ⟨Φ, hΦ⟩ := oplax_δ_comp_square (Scheme.Modules.pullback k) (Scheme.Modules.pullback ρ)
    (Scheme.Modules.pullback ρ') (Scheme.Modules.pullback j)
    (Scheme.Modules.pullbackCompIsoOfCommSq sq) A M (pullbackCompIsoOfCommSq_δ sq A M)
    (quotientAlong q e ρ hπ) β r hr (quotientAlong q' e' ρ' hπ') hβ
  exact exists_comp_eq_of_comp_iso _ θ.hom _ _ _ h' _ _ Φ
    (quotient_factor_baseChange s s' j _ k wk θ hθ sq) hh' hΦ

end HodgeAtoms.Stack
