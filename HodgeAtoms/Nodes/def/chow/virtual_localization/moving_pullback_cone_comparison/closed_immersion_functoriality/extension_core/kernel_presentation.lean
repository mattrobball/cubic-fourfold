module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.kernel_coordinates
import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.kernel_ideal
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public section
open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The kernel subbundle in compatible polynomial charts has the expected ideal,
with chosen sections lifting the complementary coordinates. -/
theorem coneSpecialization_kernelPresentation {D X : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {d : ℕ} (U A : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d A)
    (e : StackInGroupoids.Hom D V.total) (he : IsClosedImmersion e)
    (z : StackInGroupoids.Hom D X) (hz : e.vcomp V.proj = z)
    {R σ δ : Type} [CommRing R] [Fintype σ] [Fintype δ] :
    let P := CommRingCat.of (MvPolynomial δ R)
    let Q := CommRingCat.of (MvPolynomial (σ ⊕ δ) R)
    let C := Spec P
    let T := Spec Q
    ∀ (c : StackInGroupoids.Hom (schemeStack C) D)
    (τ : StackInGroupoids.Hom (schemeStack T) V.total)
    {u : X.toSchPseudofunctor.CoGrothendieck}
    (n : (map z).obj (schemePointObject c) ⟶ u)
    (_ : Nonempty (IsTerminal (CostructuredArrow.mk n)))
    (k : (map V.proj).obj (schemePointObject τ) ⟶ u)
    (_ : Nonempty (IsTerminal (CostructuredArrow.mk k)))
    (h : Spec (.of R) ⟶ u.base) [Mono h]
    (_ : k.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ h)
    (_ : n.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ h)
    (j : U.carrier ⟶ A.carrier)
    (b : σ ⊕ δ → A.carrier.val.obj (op u)) (a : δ → U.carrier.val.obj (op u)),
    let r := fun i : σ ⊕ δ => (Scheme.ΓSpecIso Q).inv (MvPolynomial.X i)
    let s := fun i : δ => (Scheme.ΓSpecIso P).inv (MvPolynomial.X i)
    let x := (map z).obj (schemePointObject c)
    let y := (map e).obj (schemePointObject c)
    let F := fun t : σ ⊕ δ → Γ(C, ⊤) =>
      ∑ i, t i • (show A.carrier.val.obj (op x) from A.carrier.val.map n.op (b i))
    ∀ (v : U.carrier.val.obj (op x))
      (_ : HEq (V.universal.1 (op y)) (j.val.app (op x) v))
      (_ : v = -(∑ i, s i • (show U.carrier.val.obj (op x) from U.carrier.val.map n.op (a i))))
      (_ : ∀ i, A.carrier.val.map n.op (b (.inr i)) =
        j.val.app (op x) (U.carrier.val.map n.op (a i)))
      (_ : Function.Injective F)
      (_ : ∀ γ : x ⟶ (map V.proj).obj (schemePointObject τ),
        A.carrier.val.map γ.op (V.universal.1 (op (schemePointObject τ))) =
          -(∑ i, γ.base.appTop (r i) •
            (show A.carrier.val.obj (op x) from A.carrier.val.map (γ ≫ k).op (b i)))),
      ∃ l : y ⟶ schemePointObject τ, Nonempty (IsTerminal (CostructuredArrow.mk l)) ∧
        (map V.proj).map l ≫ k = eqToHom (Functor.congr_obj (congrArg map hz) (schemePointObject c)) ≫ n ∧

        l.base ≫ k.base = n.base ∧
        let i : C ⟶ T := l.base
        AlgebraicGeometry.IsClosedImmersion i ∧
        (i.ker.ideal ⟨⊤, isAffineOpen_top T⟩).map (Scheme.ΓSpecIso Q).hom.hom =
          Ideal.span (Set.range (fun j : σ => (MvPolynomial.X (.inl j) : MvPolynomial (σ ⊕ δ) R))) ∧
        (∀ j : σ, ∃ w : Γ(i.ker.sheaf, ⊤), i.ker.sheafι.app ⊤ w = r (.inl j)) ∧
        ∀ j : δ, i.appTop (r (.inr j)) = s j := by
  intro P Q C T c τ u n hn k hk h mono ek en j b a r s x y F v hv hval hb inj ev
  obtain ⟨l,term,hl,base,left,right⟩ :=
    coneSpecialization_kernelCoordinates U A V e he z hz c τ n hn k hk j b a r s v hv hval hb inj ev
  refine ⟨l,term,hl,base,?_⟩
  intro i
  have cl : AlgebraicGeometry.IsClosedImmersion i := by
    obtain ⟨u',g,hg,⟨ht⟩⟩ := exists_terminal_arrow_of_isClosedImmersion he τ
    let eq := term.some.uniqueUpToIso ht
    let m : C ≅ u'.base := ((CostructuredArrow.proj _ _ ⋙
      Pseudofunctor.CoGrothendieck.forget D.toSchPseudofunctor).mapIso eq)
    have em : m.hom ≫ (show u'.base ⟶ T from g.base) = i :=
      congrArg (fun t => t.base) (CostructuredArrow.w eq.hom)
    rw [← em]
    exact AlgebraicGeometry.IsClosedImmersion.comp m.hom _
  have pr : i ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := σ ⊕ δ) (R := R))) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := δ) (R := R))) := by
    apply (cancel_mono h).mp
    rw [Category.assoc, ← ek, ← en]
    exact base
  refine ⟨cl,coneSpecialization_kernelIdeal i pr left right,?_,right⟩
  intro j
  have hm : r (.inl j) ∈ i.ker.sections ⊤ := (i.mem_ker_sections_iff).mpr (left j)
  exact ⟨i.ker.sectionMk _ hm,i.ker.sheafι_app_sectionMk _ hm⟩

end HodgeAtoms.Stack
