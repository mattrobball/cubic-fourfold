module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Pulling back the Laurent monomial `splitTorusMonomial S χ` along the identity section
`η[T.X] : S ⟶ T` of the rank-`r` split torus over `S` yields `1`. -/
theorem splitTorusMonomial_pullback_one (S : Scheme.{u}) {r : ℕ} (χ : Fin r → ℤ) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    (Scheme.Γ.map ((Over.forget S).map (η[T.X])).op) (splitTorusMonomial S χ) = 1 := by
  intro T
  let R := ULift.{u} ℤ
  let idx := ULift.{u} (Fin r)
  let Λ := TauCeti.SplitTorus.characterGroup idx
  let f : S ⟶ Spec (CommRingCat.of R) := specULiftZIsTerminal.from S
  let G₀ := TauCeti.SplitTorus.groupScheme R idx
  let e : G₀.X.left ≅ Spec (CommRingCat.of (MonoidAlgebra R Λ)) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left R Λ)
  let m : MonoidAlgebra R Λ :=
    MonoidAlgebra.single (TauCeti.SplitTorus.weightCharacter (fun i : idx => χ i.down)) 1
  -- Step 1: On the universal split torus over `Spec (ULift ℤ)`, the identity section evaluates
  -- the monomial `m` to `1`.
  have hG₀_one_aux : ∀ (G' : Grp (Over (Spec (CommRingCat.of R))))
      (_hG : G' = (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (TauCeti.DiagonalizableGroup.coordinateRing R Λ).obj))
      (hX : G'.X.left = Spec (CommRingCat.of (MonoidAlgebra R Λ))),
      (η[G'.X]).left ≫ eqToHom hX =
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R (MonoidAlgebra R Λ)).toRingHom) := by
    rintro _ rfl hX
    rw [TauCeti.hopfSpec_obj_one_left, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
    rfl
  have hG₀_one : (η[G₀.X]).left ≫ e.hom =
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R (MonoidAlgebra R Λ)).toRingHom) :=
    hG₀_one_aux G₀ (TauCeti.DiagonalizableGroup.groupScheme_def R Λ)
      (TauCeti.DiagonalizableGroup.groupScheme_X_left R Λ)
  have hG₀_eval :
      (Scheme.Γ.map (η[G₀.X]).left.op) ((Scheme.Γ.map e.hom.op) ((Scheme.ΓSpecIso _).inv m)) = 1 := by
    have hcomp :
        (Scheme.Γ.map (η[G₀.X]).left.op) ((Scheme.Γ.map e.hom.op) ((Scheme.ΓSpecIso _).inv m)) =
          (Scheme.Γ.map ((η[G₀.X]).left ≫ e.hom).op) ((Scheme.ΓSpecIso _).inv m) := by
      rw [op_comp, Functor.map_comp]
      rfl
    rw [hcomp, hG₀_one]
    let φ : CommRingCat.of (MonoidAlgebra R Λ) ⟶ CommRingCat.of R :=
      CommRingCat.ofHom (Bialgebra.counitAlgHom R (MonoidAlgebra R Λ)).toRingHom
    have hnat : φ ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv =
        (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).inv ≫
          Scheme.Γ.map (Spec.map φ).op :=
      Scheme.SpecΓIdentity.inv.naturality φ
    have hnat_m : (Scheme.Γ.map (Spec.map φ).op) ((Scheme.ΓSpecIso _).inv m) =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv (φ m) := by
      have h := (ConcreteCategory.congr_hom hnat m).symm
      exact h
    change (Scheme.Γ.map (Spec.map φ).op) ((Scheme.ΓSpecIso _).inv m) = 1
    rw [hnat_m]
    have hm : φ m = 1 := by
      change Coalgebra.counit (R := R) m = 1
      simp [m]
    rw [hm, map_one]
  -- Step 2: Base change commutes with the identity section.
  have hbase :
      ((Over.forget S).map (η[T.X])) ≫ pullback.fst G₀.X.hom f =
        ((𝟙_ (Over S)).hom ≫ f) ≫ (η[G₀.X]).left := by
    have hone : η[T.X] =
        Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map (η[G₀.X]) := by
      change η[((Over.pullback f).mapGrp.obj G₀).X] = _
      exact Functor.mapMon_obj_mon_one (Over.pullback f) G₀.toMon
    rw [hone, Functor.map_comp, Category.assoc]
    have hpb : ((Over.pullback f).map (η[G₀.X])).left ≫ pullback.fst G₀.X.hom f =
        pullback.fst (𝟙_ (Over (Spec (CommRingCat.of R)))).hom f ≫ (η[G₀.X]).left :=
      (congrArg (· ≫ pullback.fst G₀.X.hom f)
        (Over.pullback_map_left (f := f) (k := η[G₀.X]))).trans (pullback.lift_fst _ _ _)
    calc
      ((Over.forget S).map (Functor.LaxMonoidal.ε (Over.pullback f))) ≫
          ((Over.forget S).map ((Over.pullback f).map (η[G₀.X]))) ≫ pullback.fst G₀.X.hom f
        = (Functor.LaxMonoidal.ε (Over.pullback f)).left ≫
            (pullback.fst (𝟙_ (Over (Spec (CommRingCat.of R)))).hom f ≫ (η[G₀.X]).left) :=
          congrArg ((Functor.LaxMonoidal.ε (Over.pullback f)).left ≫ ·) hpb
      _ = ((Functor.LaxMonoidal.ε (Over.pullback f)).left ≫
            pullback.fst (𝟙_ (Over (Spec (CommRingCat.of R)))).hom f) ≫ (η[G₀.X]).left := by
          rw [Category.assoc]
      _ = ((𝟙_ (Over S)).hom ≫ f) ≫ (η[G₀.X]).left := by
          congr 1
          exact specULiftZIsTerminal.hom_ext _ _
  -- Step 3: Evaluate `splitTorusMonomial S χ` along `η[T.X]`.
  unfold splitTorusMonomial
  dsimp only
  have hcomp2 :
      (Scheme.Γ.map ((Over.forget S).map (η[T.X])).op)
        ((Scheme.Γ.map (pullback.fst G₀.X.hom f).op)
          ((Scheme.Γ.map e.hom.op) ((Scheme.ΓSpecIso _).inv m))) =
      (Scheme.Γ.map (((Over.forget S).map (η[T.X])) ≫ pullback.fst G₀.X.hom f).op)
        ((Scheme.Γ.map e.hom.op) ((Scheme.ΓSpecIso _).inv m)) := by
    rw [op_comp, Functor.map_comp]
    rfl
  rw [hcomp2, hbase]
  have hcomp3 :
      (Scheme.Γ.map (((𝟙_ (Over S)).hom ≫ f) ≫ (η[G₀.X]).left).op)
        ((Scheme.Γ.map e.hom.op) ((Scheme.ΓSpecIso _).inv m)) =
      (Scheme.Γ.map ((𝟙_ (Over S)).hom ≫ f).op)
        ((Scheme.Γ.map (η[G₀.X]).left.op)
          ((Scheme.Γ.map e.hom.op) ((Scheme.ΓSpecIso _).inv m))) := by
    rw [op_comp, Functor.map_comp]
    rfl
  exact hcomp3.trans (by rw [hG₀_eval, map_one])

end HodgeAtoms
