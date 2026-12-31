module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits.proper_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_generators.global_equality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_generators.local_equality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_generators.stalk_transport

/-!
# Restriction of the span of weight functions to an invariant affine open

On an affine scheme with a rank-one split torus action, the ideal spanned by the functions
of weight `c` restricts along an equivariant open immersion onto the preimage of a subset
of an invariant quotient target to the span of the weight-`c` functions there: the image
ideal is translation-stable and has the character-ideal stalks, so step E applies.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

variable {V W : Scheme} (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v]
  [LocallyOfFiniteType v] [QuasiCompact v]
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)] [IsAffine V]
  (i : W ⟶ V) [IsOpenImmersion i] [IsIntegral W] [IsSeparated (i ≫ v)]
  [LocallyOfFiniteType (i ≫ v)] [QuasiCompact (i ≫ v)] [IsAffine W]
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk (i ≫ v))]

/-- The span of the weight-`c` functions on an affine scheme restricts along an equivariant
open immersion onto a preimage under an invariant morphism to the span of the weight-`c`
functions on the open subscheme. -/
theorem map_span_weight_eq
    (hi : IsModHom 𝐆 (Over.homMk i rfl : Over.mk (i ≫ v) ⟶ Over.mk v))
    (normalV : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    (Q : Over 𝐒) [LocallyOfFiniteType Q.hom] (p : Over.mk v ⟶ Q)
    (hp : γ[𝐆, Over.mk v] ≫ p = snd 𝐆 (Over.mk v) ≫ p)
    (T : Set Q.left) (hT : Set.range i = p.left ⁻¹' T) (c : ℤ) :
    (Ideal.span {a : Γ(V, ⊤) | @IsWeightFunction K _ (Over.mk v)
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) c a}).map i.appTop.hom
      = Ideal.span {a : Γ(W, ⊤) | @IsWeightFunction K _ (Over.mk (i ≫ v))
        (Mod.scalarRestriction (gmHom).hom.hom (Over.mk (i ≫ v))) c a} := by
  obtain hne | hne := isEmpty_or_nonempty W
  · have h1 : Subsingleton Γ(W, ⊤) := by
      have h2 : (⊤ : W.Opens) = ⊥ := by
        ext x
        exact hne.elim x
      rw [h2]
      infer_instance
    exact Subsingleton.elim _ _
  refine ideal_eq_span_weight (i ≫ v) (fun x => ?_) _ c (fun t x hx => ?_) (fun x hx => ?_)
  · exact IsIntegrallyClosed.of_equiv (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  · -- translation stability of the image ideal
    have hle : Ideal.map (translation (i ≫ v) t).hom.left.appTop.hom
        (Ideal.map i.appTop.hom (Ideal.span {a : Γ(V, ⊤) | @IsWeightFunction K _ (Over.mk v)
          (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) c a}))
        ≤ Ideal.map i.appTop.hom (Ideal.span {a : Γ(V, ⊤) | @IsWeightFunction K _
          (Over.mk v) (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) c a}) := by
      rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
      apply Ideal.span_le.mpr
      intro a ha
      refine Ideal.mem_comap.mpr ?_
      have hcomp : (translation (i ≫ v) t).hom.left.appTop (i.appTop a)
          = i.appTop ((translation v t).hom.left.appTop a) := by
        have h := congrArg (fun f : W ⟶ V => f.appTop a) (translation_comp_left v i hi t)
        simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h
      have h2 : (translation (i ≫ v) t).hom.left.appTop (i.appTop a)
          = i.appTop (v.appTop (read (((t ^ c : Kˣ) : K))) * a) := by
        rw [hcomp, translation_appTop_of_isWeightFunction K v t ha]
      have e : ((translation (i ≫ v) t).hom.left.appTop.hom.comp i.appTop.hom) a
          = i.appTop.hom (v.appTop (read (((t ^ c : Kˣ) : K))) * a) := h2
      rw [e]
      exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ha))
    exact hle (Ideal.mem_map_of_mem _ hx)
  · -- stalks at closed-orbit points
    obtain ⟨y, hy⟩ := exists_closedPoint_eq (v := v)
      (Over.homMk i rfl : Over.mk (i ≫ v) ⟶ Over.mk v) x
    have hy' : i x.val = y.val := hy
    have hyV : i x.val ∈ closedPoints V := hy' ▸ y.property
    have hclosedV : IsClosed (Set.range (orbit v y).left) :=
      isClosed_orbit_of_preimage v i Q p hp hi T hT x y hy' hx
    have hyy : y = ⟨i x.val, hyV⟩ := Subtype.ext hy'.symm
    subst hyy
    have hgerm : ∀ a : Γ(V, ⊤), (i.stalkMap x.val).hom
        ((V.presheaf.germ ⊤ (i x.val) trivial) a)
        = (W.presheaf.germ ⊤ x.val trivial) (i.appTop a) := fun a =>
      ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap (f := i) (⊤ : V.Opens) x.val
        trivial) a
    have hgh : (W.presheaf.germ ⊤ x.val trivial).hom.comp i.appTop.hom
        = (i.stalkMap x.val).hom.comp
          (V.presheaf.germ ⊤ (i x.val) trivial).hom := by
      ext a
      exact (hgerm a).symm
    calc Ideal.map (W.presheaf.germ ⊤ x.val trivial).hom
          (Ideal.map i.appTop.hom (Ideal.span {a : Γ(V, ⊤) | @IsWeightFunction K _
            (Over.mk v) (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) c a}))
        = Ideal.map (i.stalkMap x.val).hom
          (Ideal.map (V.presheaf.germ ⊤ (i x.val) trivial).hom
            (Ideal.span {a : Γ(V, ⊤) | @IsWeightFunction K _ (Over.mk v)
              (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) c a})) := by
          rw [Ideal.map_map, Ideal.map_map, hgh]
      _ = Ideal.map (i.stalkMap x.val).hom
          (torificStalkCharacterIdeal v ⟨i x.val, hyV⟩ c) :=
          congrArg (Ideal.map (i.stalkMap x.val).hom)
            (torificStalkCharacterIdeal_eq_map_span_weight v normalV ⟨i x.val, hyV⟩
              hclosedV c).symm
      _ = torificStalkCharacterIdeal (i ≫ v) x c :=
          torificStalkCharacterIdeal_map_stalkMap v i hi x hyV c

end HodgeAtoms
