module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.exists_glPoint_freeMatrixHom

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.GeneralLinear
open scoped MonObj

namespace HodgeAtoms.Stack

/-- The matrix of the `T`-point `g` of the general linear group scheme: the pullback of the generic
matrix along `g`. -/
local notation3 "glMat[" R ", " r ", " g "]" =>
  fun (i j : ULift (Fin r)) =>
    ((Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv ≫
      (Over.Hom.left g ≫ eqToHom (groupScheme_X_left R r)).appTop)
        (genericMatrix R r (ULift.down i) (ULift.down j))

/-- The points of the general linear group scheme over any scheme `T` act on the free sheaf of rank
`r` on `T` through their matrices: the action is multiplicative, compatible with pullback along
maps of schemes, and simply transitive on the automorphisms of the free sheaf. -/
@[blueprint "HodgeAtoms.Stack.glPoint_freeMatrixHom_action"]
theorem glPoint_freeMatrixHom_action (R : Type u) [CommRing R] (r : ℕ) :
    (∀ (T : Over (Spec (CommRingCat.of R))) (g g' : T ⟶ (groupScheme R r).X),
      (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g * g']).hom =
        (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g']).hom ≫
          (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g]).hom) ∧
    (∀ (T T' : Over (Spec (CommRingCat.of R))) (a : T' ⟶ T) (g : T ⟶ (groupScheme R r).X),
      (Scheme.Modules.pullback a.left).map
          (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g]).hom ≫
          (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom (ULift.{u} (Fin r))).hom =
        (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom (ULift.{u} (Fin r))).hom ≫
          (FiniteLocallyFreeSheaf.freeMatrixHom (X := T'.left) glMat[R, r, a ≫ g]).hom) ∧
    (∀ (T : Over (Spec (CommRingCat.of R)))
      (α : SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r)) ≅
        SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin r))),
      ∃! g : T ⟶ (groupScheme R r).X,
        (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) glMat[R, r, g]).hom = α.hom) := by
  -- the matrices of the points over `T` are the values on the generic matrix
  have nat : ∀ (T T' : Over (Spec (CommRingCat.of R))) (a : T' ⟶ T)
      (g : T ⟶ (groupScheme R r).X) (i j : ULift.{u} (Fin r)),
      (glMat[R, r, a ≫ g]) i j = a.left.appTop ((glMat[R, r, g]) i j) := by
    intro T T' a g i j
    change ((Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv ≫
        ((a.left ≫ g.left) ≫ eqToHom (groupScheme_X_left R r)).appTop) _ = _
    rw [Category.assoc, Scheme.Hom.comp_appTop, ← Category.assoc]
    rfl
  -- the group of points over `T` is the general linear group of the global sections
  have points : ∀ T : Over (Spec (CommRingCat.of R)),
      ∃ e : (T ⟶ (groupScheme R r).X) ≃* Matrix.GeneralLinearGroup (Fin r) Γ(T.left, ⊤),
        ∀ (g : T ⟶ (groupScheme R r).X) (i j : ULift.{u} (Fin r)),
          (e g : Matrix (Fin r) (Fin r) Γ(T.left, ⊤)) i.down j.down = (glMat[R, r, g]) i j := by
    intro T
    let φ : CommRingCat.of R ⟶ Γ(T.left, ⊤) :=
      (Scheme.ΓSpecIso (.of R)).inv ≫ T.hom.appTop
    let _ : Algebra R Γ(T.left, ⊤) := φ.hom.toAlgebra
    have hbase : T.left.toSpecΓ ≫ Spec.map φ = T.hom := by
      have h1 : Spec.map φ = Spec.map T.hom.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
        rw [← Spec.map_comp]
      rw [h1, ← Scheme.toSpecΓ_naturality_assoc]
      rw [show (Spec (CommRingCat.of R)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv = 𝟙 _ from
        toSpecΓ_SpecMap_ΓSpecIso_inv _]
      rw [Category.comp_id]
    let A : Over (Spec (CommRingCat.of R)) :=
      (Spec (CommRingCat.of Γ(T.left, ⊤))).asOver (Spec (CommRingCat.of R))
    let t : T ⟶ A := Over.homMk T.left.toSpecΓ hbase
    let pre : (A ⟶ (groupScheme R r).X) →* (T ⟶ (groupScheme R r).X) :=
      { toFun := fun g => t ≫ g
        map_one' := MonObj.comp_one t
        map_mul' := fun g g' => MonObj.comp_mul t g g' }
    -- the map of coordinate rings of a point over `T`
    have preimage : ∀ g : T ⟶ (groupScheme R r).X,
        ∃ q : WithConv (coordinateHopfAlgebra R r →ₐ[R] Γ(T.left, ⊤)),
          t ≫ groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤) q = g := by
      intro g
      let ψ : CommRingCat.of (coordinateHopfAlgebra R r) ⟶ Γ(T.left, ⊤) :=
        (Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv ≫
          (g.left ≫ eqToHom (groupScheme_X_left R r)).appTop
      have hψ : T.left.toSpecΓ ≫ Spec.map ψ = g.left ≫ eqToHom (groupScheme_X_left R r) := by
        have h1 : Spec.map ψ = Spec.map (g.left ≫ eqToHom (groupScheme_X_left R r)).appTop ≫
            Spec.map (Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv := by
          rw [← Spec.map_comp]
        rw [h1, ← Scheme.toSpecΓ_naturality_assoc]
        rw [show (Spec (CommRingCat.of (coordinateHopfAlgebra R r))).toSpecΓ ≫
            Spec.map (Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv = 𝟙 _ from
          toSpecΓ_SpecMap_ΓSpecIso_inv _]
        rw [Category.comp_id]
      have h2 : eqToHom (groupScheme_X_left R r).symm ≫ (groupScheme R r).X.hom =
          Spec.map (CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R r))) := by
        have h3 := groupSchemePointMulEquiv_apply_left (R := R) r
          (coordinateHopfAlgebra R r) (WithConv.toConv (AlgHom.id R (coordinateHopfAlgebra R r)))
        have h4 := Over.w (groupSchemePointMulEquiv (R := R) r (coordinateHopfAlgebra R r)
          (WithConv.toConv (AlgHom.id R (coordinateHopfAlgebra R r))))
        rw [h3] at h4
        refine Eq.trans ?_ h4
        have h6 : Spec.map (CommRingCat.ofHom
            ((WithConv.toConv (AlgHom.id R (coordinateHopfAlgebra R r))).ofConv :
              coordinateHopfAlgebra R r →+* coordinateHopfAlgebra R r)) =
            𝟙 (Spec (CommRingCat.of (coordinateHopfAlgebra R r))) := Spec.map_id _
        erw [h6, Category.id_comp]
        rfl
      have halg : CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R r)) ≫ ψ = φ := by
        have canc : ∀ x : CommRingCat.of R ⟶ Γ(T.left, ⊤),
            (Scheme.ΓSpecIso (.of R)).inv ≫ (T.left.toSpecΓ ≫ Spec.map x).appTop = x := by
          intro x
          rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
            ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← canc (CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R r)) ≫ ψ), ← canc φ]
        have h2' : Spec.map (CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R r))) =
            eqToHom (groupScheme_X_left R r).symm ≫ (groupScheme R r).X.hom := h2.symm
        have h3 : T.left.toSpecΓ ≫
              Spec.map (CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R r)) ≫ ψ) =
            T.left.toSpecΓ ≫ Spec.map φ := by
          rw [Spec.map_comp, ← Category.assoc, hψ, h2', hbase, Category.assoc, ← Category.assoc
            (eqToHom (groupScheme_X_left R r)), eqToHom_trans, eqToHom_refl, Category.id_comp,
            Over.w g]
        rw [h3]
      let q : coordinateHopfAlgebra R r →ₐ[R] Γ(T.left, ⊤) :=
        { ψ.hom with
          commutes' := fun x => congrArg (fun k : CommRingCat.of R ⟶ Γ(T.left, ⊤) => k x) halg }
      refine ⟨WithConv.toConv q, ?_⟩
      refine Over.OverMorphism.ext ?_
      change T.left.toSpecΓ ≫ (groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤)
        (WithConv.toConv q)).left = g.left
      rw [groupSchemePointMulEquiv_apply_left]
      have hq : CommRingCat.ofHom ((WithConv.toConv q).ofConv :
          coordinateHopfAlgebra R r →+* Γ(T.left, ⊤)) = ψ := rfl
      rw [hq, ← Category.assoc, hψ, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have entry : ∀ (q : WithConv (coordinateHopfAlgebra R r →ₐ[R] Γ(T.left, ⊤)))
        (i j : ULift.{u} (Fin r)),
        (glMat[R, r, t ≫ groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤) q]) i j =
          q.ofConv (genericMatrix R r i.down j.down) := by
      intro q i j
      have h : (t ≫ groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤) q).left ≫
          eqToHom (groupScheme_X_left R r) = T.left.toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (q.ofConv : coordinateHopfAlgebra R r →+* Γ(T.left, ⊤))) := by
        change (T.left.toSpecΓ ≫ (groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤) q).left) ≫
          eqToHom (groupScheme_X_left R r) = _
        rw [groupSchemePointMulEquiv_apply_left]
        simp
      have h' : (Scheme.ΓSpecIso (.of (coordinateHopfAlgebra R r))).inv ≫
          ((t ≫ groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤) q).left ≫
            eqToHom (groupScheme_X_left R r)).appTop =
          CommRingCat.ofHom (q.ofConv : coordinateHopfAlgebra R r →+* Γ(T.left, ⊤)) := by
        rw [h, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
          ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
      exact congrArg (fun k => k (genericMatrix R r i.down j.down)) h'
    have hbij : Function.Bijective pre := by
      refine ⟨fun g g' h => ?_, fun g => ?_⟩
      · obtain ⟨q, rfl⟩ := (groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤)).surjective g
        obtain ⟨q', rfl⟩ := (groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤)).surjective g'
        have hq : ∀ i j : Fin r, q.ofConv (genericMatrix R r i j) =
            q'.ofConv (genericMatrix R r i j) := by
          intro i j
          let i' : ULift.{u} (Fin r) := ULift.up i
          let j' : ULift.{u} (Fin r) := ULift.up j
          have e1 := entry q i' j'
          have e2 := entry q' i' j'
          have e3 : (glMat[R, r, t ≫ groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤) q]) i' j' =
              (glMat[R, r, t ≫ groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤) q']) i' j' := by
            change (((Scheme.ΓSpecIso _).inv ≫ ((pre (groupSchemePointMulEquiv r _ q)).left ≫
              eqToHom (groupScheme_X_left R r)).appTop) _) = _
            rw [h]
            rfl
          exact e1.symm.trans (e3.trans e2)
        have : q = q' := by
          apply (pointsMulEquiv (R := R) (A := Γ(T.left, ⊤)) r).injective
          apply Units.ext
          ext i j
          rw [pointsMulEquiv_apply, pointsMulEquiv_apply, pointToGeneralLinear_apply,
            pointToGeneralLinear_apply]
          simpa only [genericMatrix_apply] using hq i j
        rw [this]
      · obtain ⟨q, hq⟩ := preimage g
        exact ⟨_, hq⟩
    let e₀ := MulEquiv.ofBijective pre hbij
    refine ⟨e₀.symm.trans (schemePointsMulEquiv r Γ(T.left, ⊤)), fun g i j => ?_⟩
    obtain ⟨q, rfl⟩ := preimage g
    have h0 : e₀.symm (t ≫ groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤) q) =
        groupSchemePointMulEquiv (R := R) r Γ(T.left, ⊤) q :=
      e₀.symm_apply_apply _
    change (schemePointsMulEquiv r Γ(T.left, ⊤) (e₀.symm (t ≫ _)) :
      Matrix (Fin r) (Fin r) Γ(T.left, ⊤)) i.down j.down = _
    rw [h0, schemePointsMulEquiv_groupSchemePointMulEquiv, pointsMulEquiv_apply,
      pointToGeneralLinear_apply, entry, genericMatrix_apply]
  refine ⟨fun T g g' => ?_, fun T T' a g => ?_, fun T α => ?_⟩
  · obtain ⟨e, he⟩ := points T
    have hm : (glMat[R, r, g * g']) =
        (show Matrix (ULift.{u} (Fin r)) (ULift.{u} (Fin r)) Γ(T.left, ⊤) from glMat[R, r, g]) *
          (show Matrix (ULift.{u} (Fin r)) (ULift.{u} (Fin r)) Γ(T.left, ⊤) from
            glMat[R, r, g']) := by
      funext i j
      refine (he (g * g') i j).symm.trans ?_
      rw [map_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv Equiv.ulift.symm _ _ fun k => ?_
      exact congrArg₂ (· * ·) (he g i ⟨k⟩) (he g' ⟨k⟩ j)
    rw [hm, FiniteLocallyFreeSheaf.freeMatrixHom_mul]
    rfl
  · refine (FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom
      a.left _).trans ?_
    have : (fun i j => a.left.appTop ((glMat[R, r, g]) i j)) = glMat[R, r, a ≫ g] := by
      funext i j
      exact (nat T T' a g i j).symm
    exact congrArg (fun M : Matrix (ULift.{u} (Fin r)) (ULift.{u} (Fin r)) Γ(T'.left, ⊤) =>
      (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom _).hom ≫
        (FiniteLocallyFreeSheaf.freeMatrixHom (X := T'.left) M).hom) this
  · obtain ⟨g, hg⟩ := exists_glPoint_freeMatrixHom R r T α
    obtain ⟨e, he⟩ := points T
    refine ⟨g, hg, fun g' hg' => e.injective (Units.ext ?_)⟩
    have hinj : ∀ M N : Matrix (ULift.{u} (Fin r)) (ULift.{u} (Fin r)) Γ(T.left, ⊤),
        (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) M).hom =
          (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) N).hom → M = N := by
      intro M N h
      funext j i
      have e1 : ∀ P : Matrix (ULift.{u} (Fin r)) (ULift.{u} (Fin r)) Γ(T.left, ⊤),
          FiniteLocallyFreeSheaf.unitHomFreeEquiv T.left (ULift.{u} (Fin r))
            (SheafOfModules.ιFree i ≫
              (FiniteLocallyFreeSheaf.freeMatrixHom (X := T.left) P).hom) j = P j i := by
        intro P
        erw [FiniteLocallyFreeSheaf.ιFree_freeMatrixHom, AddEquiv.apply_symm_apply]
      rw [← e1 M, ← e1 N, h]
    have h := hinj _ _ (hg'.trans hg.symm)
    ext i j
    rw [show i = (⟨i⟩ : ULift.{u} (Fin r)).down from rfl,
      show j = (⟨j⟩ : ULift.{u} (Fin r)).down from rfl, he, he, h]

end HodgeAtoms.Stack
