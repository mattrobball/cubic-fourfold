module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import Mathlib.AlgebraicGeometry.Birational.Composition

/-!
# Birational cobordism data

This structure records the actual action, its two represented no-limit open
loci, chosen geometric quotients, and the supplied compatible isomorphism of
their actual overlap images.  The invariant functions, quotient predicates,
and induced partial isomorphism are the constructions from `HodgeAtoms.quotients`.
The two optional predicates and the marked-open predicate are separate child
definitions below.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism"]
structure BirationalCobordism
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂) where
  effective : ∀ u : Kˣ,
    (ClosedPointAction.translation v u).hom = 𝟙 (Over.mk v) → u = 1
  sourceOpen : V.Opens
  targetOpen : V.Opens
  sourceOpen_nonempty : (sourceOpen : Set V).Nonempty
  targetOpen_nonempty : (targetOpen : Set V).Nonempty
  sourceOpen_invariant :
    letI := ClosedPointAction.action v
    ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ sourceOpen → (u • x).val ∈ sourceOpen
  targetOpen_invariant :
    letI := ClosedPointAction.action v
    ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ targetOpen → (u • x).val ∈ targetOpen
  sourceOpen_represents_no_limit :
    let (_, _, _, _, _, _, _, representative, _, _, _) :=
      (OrbitLimits.construction v normal).val
    representative false sourceOpen
  targetOpen_represents_no_limit :
    let (_, _, _, _, _, _, _, representative, _, _, _) :=
      (OrbitLimits.construction v normal).val
    representative true targetOpen
  Qminus : Scheme
  qminus : Qminus ⟶ 𝐒
  piMinus : Over.mk (sourceOpen.ι ≫ v) ⟶ Over.mk qminus
  geometricMinus : (quotients v normal).2.2.1 sourceOpen sourceOpen_invariant qminus piMinus
  Qplus : Scheme
  qplus : Qplus ⟶ 𝐒
  piPlus : Over.mk (targetOpen.ι ≫ v) ⟶ Over.mk qplus
  geometricPlus : (quotients v normal).2.2.1 targetOpen targetOpen_invariant qplus piPlus
  overlapOpenMinus : IsOpen (piMinus.left '' {x : sourceOpen.toScheme | x.val ∈ targetOpen})
  overlapOpenPlus : IsOpen (piPlus.left '' {x : targetOpen.toScheme | x.val ∈ sourceOpen})
  theta :
    let Ominus : Qminus.Opens :=
      ⟨piMinus.left '' {x : sourceOpen.toScheme | x.val ∈ targetOpen}, overlapOpenMinus⟩
    let Oplus : Qplus.Opens :=
      ⟨piPlus.left '' {x : targetOpen.toScheme | x.val ∈ sourceOpen}, overlapOpenPlus⟩
    Over.mk (Ominus.ι ≫ qminus) ≅ Over.mk (Oplus.ι ≫ qplus)
  theta_compatible :
    let Ominus : Qminus.Opens :=
      ⟨piMinus.left '' {x : sourceOpen.toScheme | x.val ∈ targetOpen}, overlapOpenMinus⟩
    let Oplus : Qplus.Opens :=
      ⟨piPlus.left '' {x : targetOpen.toScheme | x.val ∈ sourceOpen}, overlapOpenPlus⟩
    let Z := sourceOpen ⊓ targetOpen
    let fMinus : Z.toScheme ⟶ Qminus :=
      V.homOfLE (show Z ≤ sourceOpen from inf_le_left) ≫ piMinus.left
    let fPlus : Z.toScheme ⟶ Qplus :=
      V.homOfLE (show Z ≤ targetOpen from inf_le_right) ≫ piPlus.left
    let rMinus : Z.toScheme ⟶ Ominus.toScheme := IsOpenImmersion.lift Ominus.ι fMinus (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨⟨z.val, z.property.1⟩, z.property.2, ?_⟩
      change piMinus.left ⟨z.val, z.property.1⟩ = piMinus.left (V.homOfLE _ z)
      apply congrArg piMinus.left
      exact Subtype.ext (V.homOfLE_apply (show Z ≤ sourceOpen from inf_le_left)
        (show Z from z)).symm)
    let rPlus : Z.toScheme ⟶ Oplus.toScheme := IsOpenImmersion.lift Oplus.ι fPlus (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨⟨z.val, z.property.2⟩, z.property.1, ?_⟩
      change piPlus.left ⟨z.val, z.property.2⟩ = piPlus.left (V.homOfLE _ z)
      apply congrArg piPlus.left
      exact Subtype.ext (V.homOfLE_apply (show Z ≤ targetOpen from inf_le_right)
        (show Z from z)).symm)
    rMinus ≫ theta.hom.left = rPlus
  kappa1 : Qminus ≅ X₁
  kappa1_over : kappa1.hom ≫ x₁ = qminus
  kappa2 : Qplus ≅ X₂
  kappa2_over : kappa2.hom ≫ x₂ = qplus
  endpoint_compatibility :
    letI : IsIntegral Qminus := geometricMinus.1
    letI : IsIntegral Qplus := geometricPlus.1
    letI : IsIntegral ((Over.forget 𝐒).obj (Over.mk qminus)) := geometricMinus.1
    letI : IsIntegral ((Over.forget 𝐒).obj (Over.mk qplus)) := geometricPlus.1
    let overlap :=
      (quotients v normal).2.2.2 sourceOpen targetOpen
        sourceOpen_nonempty targetOpen_nonempty
        sourceOpen_invariant targetOpen_invariant
        qminus qplus piMinus piPlus geometricMinus geometricPlus overlapOpenMinus overlapOpenPlus theta theta_compatible
    have : IsDominant overlap.1.target.ι :=
      AlgebraicGeometry.Opens.isDominant_ι overlap.1.dense_target
    have : IsDominant overlap.1.toPartialMap.hom := by
      change IsDominant (overlap.1.iso.hom ≫ overlap.1.target.ι)
      infer_instance
    ((overlap.1).toRationalMap).comp
        (kappa2.hom.toRationalMap) =
      (kappa1.hom.toRationalMap).comp φ.toRationalMap

end


section



end


section


end


end HodgeAtoms
