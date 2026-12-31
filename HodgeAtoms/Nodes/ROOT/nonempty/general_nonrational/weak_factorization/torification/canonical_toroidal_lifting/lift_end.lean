module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Hironaka.Scheme.IdealSheaf.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.end_ideal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.end_lift_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_end_toroidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side_exists

/-!
# The canonical lift of one end of a cobordism, over the good quotient of the lifted cobordism
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of ℂ))

variable {X : Scheme} (x : X ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral X] [IsSeparated x]
  [LocallyOfFiniteType x] [QuasiCompact x]
  (normal : ∀ z : X, IsIntegrallyClosed (X.presheaf.stalk z))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk x)]
  [actX : ModObj (Grp.X (multiplicativeGroupScheme ℂ)) (Over.mk x)]
  (Q : Over (Spec (CommRingCat.of ℂ))) [IsSeparated Q.hom] (q : Over.mk x ⟶ Q)
  [IsAffineHom q.left]

/-- In the situation of `IsNormalizedBlowUp.exists_end_square`, let `rQ : Q' ⟶ Q` be the normalized
blow-up along `J`, let `P'` be a quotient of the open subset `E'` of `W'` over the end `E`, and let
`fe : P' ⟶ P` be the induced morphism, which is the normalized blow-up along the pullback of `J`.
Then `P'` has a canonical toroidal lift `h : Z ⟶ P'` for the points outside the support of `J`, and
`Z` is toroidal over `Q'` for these points and their image. -/
theorem IsNormalizedBlowUp.exists_lift_end [Smooth x] [IsIntegral Q.left]
    [LocallyOfFiniteType Q.hom] (hpi : actX.smul ≫ q = snd 𝔾 (Over.mk x) ≫ q)
    (hgoodX : affineGoodQuotient 𝔾 (Over.mk x) Q actX q hpi)
    (heff : ∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾, (TauCeti.translation (Over.mk x) t).hom = 𝟙 (Over.mk x) → t = 1)
    (hactX : actX = Mod.scalarRestriction (gmHom).hom.hom (Over.mk x))
    (hq : γ[𝐆, Over.mk x] ≫ q = snd 𝐆 (Over.mk x) ≫ q) (e : Bool) {U U' : X.Opens}
    (hU : (OrbitLimits.construction x normal).val.2.2.2.2.2.2.2.1 e U)
    (hU' : (OrbitLimits.construction x normal).val.2.2.2.2.2.2.2.1 (!e) U')
    (hne : (U : Set X).Nonempty) (hne' : (U' : Set X).Nonempty)
    (E P : Over 𝐒) [IsIntegral P.left] [actE : ModObj 𝔾 E] (iE : E ⟶ Over.mk x) [IsModHom 𝔾 iE]
    [IsOpenImmersion iE.left] (hE : iE.left.opensRange = U) (p : E ⟶ P)
    (hp : actE.smul ≫ p = snd 𝔾 E ≫ p) (hgood : affineGoodQuotient 𝔾 E P actE p hp)
    (r : P ⟶ Q) [IsSeparated r.left] (hr : p ≫ r = iE ≫ q)
    (hloc : ∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(X, q.left ⁻¹ᵁ O)),
      (if e then 0 < d else d < 0) →
      (∀ (u : ℂˣ) (hle : q.left ⁻¹ᵁ O ≤ (translation x u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O),
        (translation x u).hom.left.appLE _ _ hle h =
          X.presheaf.map (homOfLE le_top).op (x.appTop (read ((u ^ d : ℂˣ) : ℂ))) * h) →
      X.basicOpen h ≤ U →
        ∃ D : P.left.Opens, IsAffineOpen D ∧ p.left ⁻¹ᵁ D = iE.left ⁻¹ᵁ X.basicOpen h)
    {N : ℕ} (c : Fin N → ℤ) (J : Q.left.IdealSheafData) (W' Q' : Over 𝐒) [IsIntegral W'.left]
    [LocallyOfFiniteType W'.hom] [IsIntegral Q'.left] [LocallyOfFiniteType Q'.hom]
    [actW' : ModObj 𝔾 W'] (pi' : W' ⟶ Q') (hpi' : actW'.smul ≫ pi' = snd 𝔾 W' ≫ pi')
    (hgood' : affineGoodQuotient 𝔾 W' Q' actW' pi' hpi') (f : W' ⟶ Over.mk x) [IsModHom 𝔾 f]
    (hf : IsNormalizedBlowUp (J.comap q.left) f.left)
    (hideal : ∀ (T : Q.left.Opens) (hT : IsAffineOpen T) (V : Over 𝐒) [IsAffine V.left]
      [ModObj 𝔾 V] (i : V ⟶ Over.mk x) [IsModHom 𝔾 i] [IsOpenImmersion i.left]
      (_ : i.left ''ᵁ ⊤ = q.left ⁻¹ᵁ T) (h : ⊤ ≤ i.left ⁻¹ᵁ q.left ⁻¹ᵁ T),
      ((J.comap q.left).ideal ⟨q.left ⁻¹ᵁ T, hT.preimage q.left⟩).map (i.left.appLE _ ⊤ h).hom =
        ∏ j, Ideal.span {a | IsWeightFunction ℂ V (c j) a})
    (hsat : ∀ (T : Q.left.Opens) (hT : IsAffineOpen T) (V : Over 𝐒) [IsAffine V.left]
      [ModObj 𝔾 V] (i : V ⟶ Over.mk x) [IsModHom 𝔾 i] [IsOpenImmersion i.left]
      (_ : i.left ''ᵁ ⊤ = q.left ⁻¹ᵁ T) (h : ⊤ ≤ i.left ⁻¹ᵁ q.left ⁻¹ᵁ T),
      ∀ m ∈ (J.comap q.left).ideal ⟨q.left ⁻¹ᵁ T, hT.preimage q.left⟩,
        IsWeightFunction ℂ V (∑ j, c j) (i.left.appLE _ ⊤ h m) →
          ∃ D : Q'.left.Opens, IsAffineOpen D ∧ pi'.left.base ⁻¹' (D : Set Q'.left) =
            generatorLocus (J.comap q.left) f.left ⟨q.left ⁻¹ᵁ T, hT.preimage q.left⟩ m)
    (hchar : ∀ (V : Over 𝐒) [IsAffine V.left] [ModObj 𝔾 V] (i : V ⟶ Over.mk x) [IsModHom 𝔾 i]
      [IsOpenImmersion i.left] {n : ℕ} (z : Fin n → Γ(V.left, ⊤)) (w : Fin n → ℤ)
      (_ : ∀ k, IsWeightFunction ℂ V (w k) (z k))
      (h : V.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))) [Etale h]
      (_ : h ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = V.hom)
      (_ : ∀ k, h.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X k)) = z k)
      (z₀ : 𝟙_ (Over 𝐒) ⟶ V) (k : Fin n),
      ∃ j, ∀ t : ℂˣ, (∀ s : 𝟙_ (Over 𝐒) ⟶ 𝔾,
        multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
          (toUnit (Scheme.asOver (Spec (CommRingCat.of ℂ)) 𝐒) ≫ s) = t →
        z₀ ≫ (TauCeti.translation V s).hom = z₀) → t ^ w k = t ^ c j)
    [Stacks.AlgebraicGeometry.IsNormal Q.left] [TauCeti.AlgebraicGeometry.IsNormalScheme P.left]
    [QuasiCompact W'.hom] [IsSeparated Q'.hom] [QuasiCompact Q'.hom] [Surjective pi'.left]
    (hPn : ∀ z : P.left, IsIntegrallyClosed (P.left.presheaf.stalk z)) [IsSeparated P.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom]
    (rQ : Q' ⟶ Q) (hrQ : IsNormalizedBlowUp J rQ.left) (hpiQ : pi' ≫ rQ = f ≫ q) (E' P' : Over 𝐒)
    [QuasiCompact E'.hom] [LocallyOfFiniteType E'.hom] [IsIntegral P'.left] [IsSeparated P'.hom]
    [LocallyOfFiniteType P'.hom] [QuasiCompact P'.hom] (iE' : E' ⟶ W') (p' : E' ⟶ P')
    [Surjective p'.left] (fE : E' ⟶ E) (hfE : fE ≫ iE = iE' ≫ f) (fe : P' ⟶ P)
    (hfe : p' ≫ fe = fE ≫ p) (hblow : IsNormalizedBlowUp (J.comap r.left) fe.left)
    (r' : P' ⟶ Q') (hr' : p' ≫ r' = iE' ≫ pi') (hr'Q : r' ≫ rQ = fe ≫ r) (T : W'.left.Opens)
    (hT : ∀ y, y ∈ T ↔ f.left y ∉ (J.comap q.left).support) (Utor : P'.left.Opens)
    (hUtor : ∀ y, y ∈ Utor ↔ fe.left y ∉ (J.comap r.left).support) :
    ∃ (Y Z : Over 𝐒) (_ : IsIntegral Z.left) (_ : IsSeparated Z.hom)
      (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom) (rho : Y ⟶ P) (r₀ : Z ⟶ Y)
      (h : Z ⟶ P'), IsCanonicalToroidalLiftSide
        (fun X => (Hironaka.Resolution.BRFunctor ℂ).seq X.obj.left) r.left J fe.left Utor rho r₀ h ∧
      ∃ hQ : IsOpen (pi'.left '' (T : Set W'.left)),
        IsToroidalMorphism (h.left ⁻¹ᵁ Utor) ⟨_, hQ⟩ (h ≫ r') := by
  have hPn' : TauCeti.AlgebraicGeometry.IsNormalScheme P.left := ⟨fun _ => inferInstance, hPn⟩
  obtain ⟨Y, Z, i₁, i₂, i₃, i₄, rho, r₀, h, hside, H⟩ :=
    hblow.exists_canonicalToroidalLiftSide hPn r.left J fe Utor hUtor fun y hy =>
      hf.exists_end_lift_chart x normal Q q hpi hgoodX heff hactX hq e hU hU' hne hne' E P iE hE p
        hp hgood r hr hloc c J W' Q' pi' hpi' hgood' f hideal hsat hchar E' P' iE' p' fE hfE fe hfe
        r' hr' y hy
  obtain ⟨hsatT, hQ, htor⟩ :=
    hf.isToroidalMorphism_of_end_lift x normal Q q hpi hgoodX heff hactX hq e hU hU' hne hne' E P iE
      hE p hp hgood r hr hloc c J W' Q' pi' hpi' hgood' f hideal hsat hchar rQ hrQ hpiQ P' Z fe
      hblow r' hr'Q h H T hT
  refine ⟨Y, Z, i₁, i₂, i₃, i₄, rho, r₀, h, hside, hQ, ?_⟩
  have h1 : (h ≫ r').left ⁻¹ᵁ (⟨_, hQ⟩ : Q'.left.Opens) = h.left ⁻¹ᵁ Utor := by
    have h2 : r'.left ⁻¹ᵁ (⟨_, hQ⟩ : Q'.left.Opens) = Utor := by
      ext y
      obtain ⟨s, rfl⟩ := p'.left.surjective y
      have h3 : r'.left (p'.left s) = pi'.left (iE'.left s) :=
        congrArg (fun g : E' ⟶ Q' => g.left s) hr'
      have h4 : fe.left (p'.left s) = p.left (fE.left s) :=
        congrArg (fun g : E' ⟶ P => g.left s) hfe
      have h5 : r.left (p.left (fE.left s)) = q.left (iE.left (fE.left s)) :=
        congrArg (fun g : E ⟶ Q => g.left (fE.left s)) hr
      have h6 : iE.left (fE.left s) = f.left (iE'.left s) :=
        congrArg (fun g : E' ⟶ Over.mk x => g.left s) hfE
      have h7 : r'.left (p'.left s) ∈ pi'.left '' (T : Set W'.left) ↔ p'.left s ∈ Utor := by
        rw [h3, hsatT, hT, hUtor, h4, mem_support_comap, mem_support_comap, h5, h6]
      exact h7
    rw [← h2]
    rfl
  rw [h1] at htor
  exact htor

end HodgeAtoms
