module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints

/-!
# The vector group scheme `V(F)` of a finite locally free module

`V(F) = Spec_X Sym(F^∨)` is Tau Ceti's geometric total space `totalSpaceScheme X`; `V(u)` is
`Spec Sym(u^∨)`, its map; `𝕍(F)` is the presheaf `(g : T' → T) ↦
Γ(T', g^*F)` on `Sch/T`, with `Γ(T', g^*F)` written `Hom(g^*𝒪_T, g^*F)` so that its
restriction maps are Mathlib's `Pseudofunctor.presheafHom` for the pullback pseudofunctor.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry Scheme.AffineZariskiSite
open TauCeti.AlgebraicGeometry (totalSpaceScheme)
open scoped TensorProduct

universe u

namespace HodgeAtoms.VectorGroupScheme

variable {X : Scheme.{0}}


/-- The restriction `Sym_{Γ(U)} Γ(M, U) → Sym_{Γ(V)} Γ(M, V)` for opens `V ≤ U`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sym_restriction"]
def symRestrict (M : X.Modules) {U V : X.Opens} (h : V ≤ U) :
    SymmetricAlgebra Γ(X, U) Γ(M, U) →+* SymmetricAlgebra Γ(X, V) Γ(M, V) :=
  letI : Algebra Γ(X, U) Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Algebra Γ(X, U) (SymmetricAlgebra Γ(X, V) Γ(M, V)) :=
    ((algebraMap Γ(X, V) (SymmetricAlgebra Γ(X, V) Γ(M, V))).comp
      (algebraMap Γ(X, U) Γ(X, V))).toAlgebra
  letI : Module Γ(X, U) Γ(M, V) := Module.compHom _ (algebraMap Γ(X, U) Γ(X, V))
  (SymmetricAlgebra.lift (R := Γ(X, U)) (A := SymmetricAlgebra Γ(X, V) Γ(M, V))
    { toFun := fun m => SymmetricAlgebra.ι Γ(X, V) Γ(M, V) (M.presheaf.map (homOfLE h).op m)
      map_add' := fun a b => by simp
      map_smul' := fun r m => by
        rw [RingHom.id_apply, M.map_smul (homOfLE h) r m, map_smul, Algebra.smul_def]
        rfl }).toRingHom

/-- The presheaf of rings `U ↦ Sym_{Γ(X, U)} Γ(M, U)` on the opens of `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sym_presheaf"]
def symPresheaf (M : X.Modules) : X.Opensᵒᵖ ⥤ CommRingCat where
  obj U := CommRingCat.of (SymmetricAlgebra Γ(X, U.unop) Γ(M, U.unop))
  map {U V} i := CommRingCat.ofHom (symRestrict M i.unop.le)
  map_id U := by
    obtain ⟨U⟩ := U
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change symRestrict M (le_refl U) x = x
    induction x using SymmetricAlgebra.induction with
    | algebraMap r =>
      have restrict_scalar (P : X.Modules) {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) :
          symRestrict P h (algebraMap Γ(X, U) (SymmetricAlgebra Γ(X, U) Γ(P, U)) s) =
            algebraMap Γ(X, V) (SymmetricAlgebra Γ(X, V) Γ(P, V))
              (X.presheaf.map (homOfLE h).op s) := by
        simp [symRestrict]
        rfl
      simpa using restrict_scalar M (le_refl U) r
    | ι m => simp [symRestrict]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  map_comp {U V W} f g := by
    obtain ⟨U⟩ := U
    obtain ⟨V⟩ := V
    obtain ⟨W⟩ := W
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change symRestrict M (g.unop.le.trans f.unop.le) x =
      symRestrict M g.unop.le (symRestrict M f.unop.le x)
    induction x using SymmetricAlgebra.induction with
    | algebraMap r =>
      have restrict_scalar (P : X.Modules) {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) :
          symRestrict P h (algebraMap Γ(X, U) (SymmetricAlgebra Γ(X, U) Γ(P, U)) s) =
            algebraMap Γ(X, V) (SymmetricAlgebra Γ(X, V) Γ(P, V))
              (X.presheaf.map (homOfLE h).op s) := by
        simp [symRestrict]
        rfl
      simp only [restrict_scalar, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        homOfLE_comp]
    | ι m =>
      simp [symRestrict, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        homOfLE_comp]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

/-- The structure map `𝒪_X ⟶ Sym M` of presheaves of rings. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sym_unit"]
def symUnit (M : X.Modules) : X.presheaf ⟶ symPresheaf M where
  app U := CommRingCat.ofHom (algebraMap Γ(X, U.unop) (SymmetricAlgebra Γ(X, U.unop) Γ(M, U.unop)))
  naturality {U V} i := by
    obtain ⟨U⟩ := U
    obtain ⟨V⟩ := V
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    have h : symRestrict M i.unop.le
        (algebraMap Γ(X, U) (SymmetricAlgebra Γ(X, U) Γ(M, U)) r) =
          algebraMap Γ(X, V) (SymmetricAlgebra Γ(X, V) Γ(M, V))
            (X.presheaf.map (homOfLE i.unop.le).op r) := by
      simp [symRestrict]
      rfl
    exact h.symm






-- Retired node (ledger RETIRE onto GrothendieckTopology.over (Scheme.fppfTopology.over (Spec ℂ)) T; user "No delete. Retire.", Nov 11 2026): kept, unused.




/-! The point description is split into the identification of the two section presheaves and the
finite locally free duality that turns sections into functionals. -/










end HodgeAtoms.VectorGroupScheme
