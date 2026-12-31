module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.torsor_cocycle
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.coordinates
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.cocycle_line_twist
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine

/-! # The character line of a torsor with homogeneous coordinates -/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- Let a split torus act on `V`, let `x` be functions on `V` on which it acts by its `i`-th
coordinate, and let `q` be an equivariant map from a torsor `E` to `V` along which the functions
`x` have no common zero. If `g` is the morphism from the base of the torsor to projective space
with homogeneous coordinates `x`, the line glued by the `i`-th coordinate character is the
pullback of the twisting sheaf along `g`. -/
theorem cocycleLine_iso_twist {σ κ : Type u} [Finite σ] (i : σ)
    [IsAffineHom (SplitTorus.groupScheme K σ).X.hom] {W E V : Over S}
    [ModObj (SplitTorus.groupScheme K σ).X E] [ModObj (SplitTorus.groupScheme K σ).X V]
    (p : E ⟶ W) [IsFppfGTorsor (G := (SplitTorus.groupScheme K σ).X) p] (q : E ⟶ V)
    [IsModHom (SplitTorus.groupScheme K σ).X q] (x : κ → Γ(V.left, ⊤))
    (hact : ∀ (j : κ) (R : Type u) [CommRing R] [Algebra K R]
      (g : (Spec (CommRingCat.of R)).asOver S ⟶ (SplitTorus.groupScheme K σ).X)
      (v : (Spec (CommRingCat.of R)).asOver S ⟶ V),
      let gi : R := ↑(SplitTorus.schemePointsMulEquiv (R := K) (A := R) g i)
      let gi' : Γ(((Spec (CommRingCat.of R)).asOver S).left, ⊤) :=
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv gi
      (lift g v ≫ γ[(SplitTorus.groupScheme K σ).X, V]).left.appTop (x j) =
        gi' * v.left.appTop (x j))
    (hcov : ∀ w : E.left, ∃ j, q.left w ∈ V.left.basicOpen (x j))
    (b : W.left ≅ W.left) (hb : b.hom = 𝟙 W.left)
    (D : CocycleLine (p.left ≫ b.hom)
      (torsorCocycle p b (splitTorusOverSpecIso K σ).symm (Finsupp.single i 1)))
    (g : W.left ⟶ Proj (MvPolynomial.homogeneousSubmodule κ K))
    (hpt : ∀ (R : Type u) [CommRing R] [Algebra K R]
      (w : (Spec (CommRingCat.of R)).asOver S ⟶ E),
      ∃ hf : (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule κ K)).toIdeal.map
          (MvPolynomial.eval₂Hom
            (((Spec (CommRingCat.of R)).asOver S).hom.appTop.hom.comp
              (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
            (fun j => (w ≫ q).left.appTop (x j))) = ⊤,
        w.left ≫ p.left ≫ g =
          Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule κ K)
            (MvPolynomial.eval₂Hom
              (((Spec (CommRingCat.of R)).asOver S).hom.appTop.hom.comp
                (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
              (fun j => (w ≫ q).left.appTop (x j))) hf) :
    Nonempty (D.line.obj ≅ (Scheme.Modules.pullback g).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule κ K) 1)) := by
  have : IsAffineHom p.left := fppfTorsor_isAffineHom (G := (SplitTorus.groupScheme K σ).X) p
  have : Flat p.left := IsFppfGTorsor.isFlat (G := (SplitTorus.groupScheme K σ).X) (π := p)
  have : Surjective p.left :=
    IsFppfGTorsor.isSurjective (G := (SplitTorus.groupScheme K σ).X) (π := p)
  have hs : ⨆ j, E.left.basicOpen (q.left.appTop (x j)) = ⊤ := by
    refine top_unique fun w _ => ?_
    obtain ⟨j, hj⟩ := hcov w
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨j, ?_⟩
    rw [← Scheme.preimage_basicOpen_top]
    exact hj
  have hg := isBlockMap_of_affine_points (E := E) (fun j => q.left.appTop (x j)) hs
    (p.left ≫ g) (fun R _ _ w => hpt R w)
  refine cocycleLine_iso_twistingSheaf (p.left ≫ b.hom) D
    (W.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
    (fun j => q.left.appTop (x j))
    (fun j _ f₁ f₂ e => torsorCocycle_coordinate (splitTorusOverSpecIso K σ).symm
      (Finsupp.single i 1) p b q (x j) (smul_coordinate_of_affine i (x j) (hact j)) f₁ f₂ e)
    hs g ?_
  have h1 : (p.left ≫ b.hom) ≫ g = p.left ≫ g := by rw [hb, Category.comp_id]
  have h2 : (p.left ≫ b.hom).appTop.hom.comp
      (W.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) =
      E.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom := by
    have h3 : E.hom = (p.left ≫ b.hom) ≫ W.hom := by
      rw [hb, Category.comp_id, Over.w]
    rw [h3, Scheme.Hom.comp_appTop (p.left ≫ b.hom) W.hom]
    rfl
  rw [h1, h2]
  exact hg

end HodgeAtoms.Stack
