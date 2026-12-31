module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.chamberSemistableLocus

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms



section InvariantSections

variable {X Y : Scheme}



end InvariantSections

/-- Relative GIT chamber data for a projective multiplicative-group action, with a
relatively ample linearized line bundle and a nonempty set of character twists. -/
@[blueprint "change.c01a9a795dcb6509d5005b9f"]
structure RelativeGitChamber
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y) : Type 1 where
  /-- The structure morphism $p : X \to Y$ is projective in Grothendieck's sense: a closed
  immersion into the projective bundle of a finite type quasi-coherent module on `Y`. -/
  isProjective_p : IsGrothendieckProjective p.left
  /-- The $\mathbb{G}_m$-action on the base scheme $Y$ is trivial. -/
  actionY_trivial :
    ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk y) =
      snd (splitTorusOver S (Fin 1)).X (Over.mk y)
  /-- The morphism $p : X \to Y$ is $\mathbb{G}_m$-invariant. -/
  p_invariant :
    ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x) ≫ p =
      snd (splitTorusOver S (Fin 1)).X (Over.mk x) ≫ p
  /-- The line bundle carrying the untwisted linearization. -/
  lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X
  /-- The line bundle is relatively ample for the projective morphism. -/
  relativelyAmple : IsSheafRelativelyAmple p.left lineBundle
  /-- The untwisted linearization on the line bundle. -/
  linearization :
    @CoherentLinearizationGeneral S (splitTorusOver S (Fin 1)).X inferInstance
      X x instX lineBundle.obj
  /-- The $r$-twisted coherent $\mathbb{G}_m$-linearization $\rho_r$ on `TauCeti.tensorPow lineBundle.obj d`,
  obtained by scaling the untwisted linearization by $t^{-dr}$. -/
  characterTwist (r : ℤ) (d : ℕ) :
    @CoherentLinearizationGeneral S (splitTorusOver S (Fin 1)).X inferInstance
      X x instX (TauCeti.tensorPow lineBundle.obj d)
  /-- Explicit character-scaling law $\rho_{r,d}(t) = t^{-dr}\rho_{0,d}(t)$: on every open $U$ of
  $\mathbb{G}_{m,S} \times_S X$, `(characterTwist r d).pullbackIso.hom.app U` scales
  the tensor-power linearization by the pullback along $\mathbb{G}_{m,S} \times_S X \to
  \mathbb{G}_{m,S} \to \mathbb{G}_{m,\mathbb{Z}}$ of the character monomial
  $t^{-dr} \in \mathbb{Z}[t, t^{-1}]$. -/
  characterTwist_spec :
    let G := (splitTorusOver S (Fin 1)).X
    let P : Scheme.{0} := (G ⊗ Over.mk x).left
    let a_X : P ⟶ X := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk x))
    let q_X : P ⟶ X := (Over.forget S).map (snd G (Over.mk x))
    let π : P ⟶ G.left := (Over.forget S).map (fst G (Over.mk x))
    let GZ := (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X
    let CZ := MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 1 →₀ ℤ))
    let prZ : G.left ⟶ GZ.left :=
      ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).counit.app GZ).left
    let hG : GZ.left = Spec (CommRingCat.of CZ) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
        (TauCeti.SplitTorus.characterGroup (Fin 1))
    ∀ (r : ℤ) (d : ℕ) (U : P.Opens)
      (m : Γ((Scheme.Modules.pullback a_X).obj (TauCeti.tensorPow lineBundle.obj d), U)),
      (pullbackTensorPowComparison q_X lineBundle.obj d).app U
        ((characterTwist r d).pullbackIso.hom.app U m) =
        (let χ : CZ := MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-((d : ℤ) * r))))
          (1 : ULift.{0} ℤ)
         let v := (TauCeti.tensorPowMap linearization.pullbackIso.hom d).app U
           ((pullbackTensorPowComparison a_X lineBundle.obj d).app U m)
         (P.presheaf.map U.leTop.op
           ((π ≫ prZ).appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of CZ)).inv χ))) • v)
  /-- The set of chamber twist parameters $r \in \mathbb{Z}$ included in the chamber data. -/
  twists : Set ℤ
  /-- At least one twist is part of the chamber. -/
  twists_nonempty : twists.Nonempty
  /-- For each $r \in \mathrm{twists}$, the quasi-coherent nonnegatively graded
  $\mathcal{O}_Y$-algebra of $\rho_r$-invariant sections along $p$. -/
  invariantGradedAlgebra (r : ℤ) (hr : r ∈ twists) : QuasiCoherentGradedAlgebra Y
  /-- Inclusion of the degree-$d$ graded piece of `invariantGradedAlgebra r hr` over an affine open
  $W \subseteq Y$ into the sections of `TauCeti.tensorPow lineBundle.obj d` over $p^{-1}(W)$. -/
  sectionMap (r : ℤ) (hr : r ∈ twists) (W : Y.affineOpens) (d : ℕ) :
    let pX : X ⟶ Y := p.left
    letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
      Module.compHom _ (pX.app W.1).hom
    (invariantGradedAlgebra r hr).obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
      Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1)
  /-- The section inclusion `sectionMap` is injective on every affine open and in every degree. -/
  sectionMap_injective (r : ℤ) (hr : r ∈ twists) (W : Y.affineOpens) (d : ℕ) :
    Function.Injective (sectionMap r hr W d)
  /-- Compatibility of `sectionMap` with restriction across affine opens $W \le W'$ of $Y$. -/
  sectionMap_res (r : ℤ) (hr : r ∈ twists) {W W' : Y.affineOpens} (h : W ≤ W') (d : ℕ)
      (s : (invariantGradedAlgebra r hr).obj.gradedSectionsGrading W'.1 d) :
    let pX : X ⟶ Y := p.left
    sectionMap r hr W d
      ⟨(invariantGradedAlgebra r hr).obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
        ((invariantGradedAlgebra r hr).obj.restrictGradedSectionsGradedHom
          (homOfLE h)).map_mem s.2⟩ =
      (TauCeti.tensorPow lineBundle.obj d).presheaf.map
        (homOfLE (Set.preimage_mono h : pX ⁻¹ᵁ W.1 ≤ pX ⁻¹ᵁ W'.1)).op
        (sectionMap r hr W' d s)
  /-- Exact characterization of `(invariantGradedAlgebra r hr).grading W d` as the submodule of
  $\rho_r$-invariant sections of `TauCeti.tensorPow lineBundle.obj d` over $p^{-1}(W)$. -/
  sectionMap_range_iff_invariant (r : ℤ) (hr : r ∈ twists) (W : Y.affineOpens) (d : ℕ)
      (s : Γ(TauCeti.tensorPow lineBundle.obj d, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)) :
    s ∈ Set.range (sectionMap r hr W d) ↔
      (let G := (splitTorusOver S (Fin 1)).X
       let pX : X ⟶ Y := p.left
       let a_X : (G ⊗ Over.mk x).left ⟶ X :=
         (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk x))
       let q_X : (G ⊗ Over.mk x).left ⟶ X :=
         (Over.forget S).map (snd G (Over.mk x))
       let hpre : q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) ≤ a_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) :=
         (congrArg (fun f : (G ⊗ Over.mk x) ⟶ Over.mk y =>
           (f.left : (G ⊗ Over.mk x).left ⟶ Y) ⁻¹ᵁ W.1) p_invariant).symm.le
       (characterTwist r d).pullbackIso.hom.app (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1))
         (Scheme.Hom.pullbackSectionsLE a_X (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1)
           (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) hpre s) =
         Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1) s)
  /-- The section inclusion preserves the unit in degree zero. -/
  sectionMap_one (r : ℤ) (hr : r ∈ twists) (W : Y.affineOpens) :
    sectionMap r hr W 0 ⟨1, SetLike.one_mem_graded _⟩ =
      (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1))
  /-- The section inclusion preserves multiplication of homogeneous elements. -/
  sectionMap_mul (r : ℤ) (hr : r ∈ twists) (W : Y.affineOpens) (m n : ℕ)
      (s : (invariantGradedAlgebra r hr).obj.gradedSectionsGrading W.1 m)
      (t : (invariantGradedAlgebra r hr).obj.gradedSectionsGrading W.1 n) :
    sectionMap r hr W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
      (TauCeti.tensorPowAddIso lineBundle.obj m n).hom.app _
        (tmulRight (TauCeti.tensorPow lineBundle.obj m)
          (sectionMap r hr W n t) (sectionMap r hr W m s))

  /-- The relative quotient map, with its scheme-theoretic chart equations and good quotient law. -/
  quotient (r : ℤ) (hr : r ∈ twists) :
    let G := (splitTorusOver S (Fin 1)).X
    let A := invariantGradedAlgebra r hr
    let f := fun W d s => sectionMap r hr W d s
    let U := chamberSemistableLocus p.left lineBundle A f
    let P := Over.mk (U.ι ≫ x)
    let Q := Over.mk (A.obj.relativeProjToBase ≫ y)
    let i : P ⟶ Over.mk x := Over.homMk U.ι (by rfl)
    { q : P ⟶ Q //
      q.left ≫ A.obj.relativeProjToBase = U.ι ≫ p.left ∧
      IsChamberQuotientOnCharts p.left lineBundle A f q.left ∧
      ∃ act : ModObj G P,
        act.smul ≫ i = (G ◁ i) ≫ ModObj.smul (M := G) (X := Over.mk x) ∧
        ∃ hq : act.smul ≫ q = snd G P ≫ q,
          affineGoodQuotient G P Q act q hq }



end HodgeAtoms
