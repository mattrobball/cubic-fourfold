module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.DifferentialMap
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.RelativeFrobenius
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Triangle
import Oka.Algebra.Category.ModuleCat.Sheaf.Stalk

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The triangle of relative differentials for schemes: the canonical exact
sequence `f^* Omega_{Y/S} -> Omega_{X/S} -> Omega_{X/Y} -> 0` with maps and
compatibilities coming from functoriality of relative differentials. Exactness
is stalkwise: the second map is surjective on every stalk, and on every stalk
its kernel is the range of the first map. -/
@[blueprint "stacks_01UX_general"]
theorem schemeDifferentialPair_triangle {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) :
    ∃ (φ : (Scheme.Modules.pullback f).obj (schemeDifferentialPair g).1 ⟶
           (schemeDifferentialPair (f ≫ g)).1)
      (ψ : (schemeDifferentialPair (f ≫ g)).1 ⟶ (schemeDifferentialPair f).1),
      (∀ (U : Y.Opens) (b : Y.sheaf.obj.obj (op U)),
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ φ).app U)
            ((schemeDifferentialPair g).2.d b) =
          (schemeDifferentialPair (f ≫ g)).2.d (f.c.app (op U) b))
      ∧ (∀ (U : X.Opens) (a : X.sheaf.obj.obj (op U)),
        ψ.val.app (op U) ((schemeDifferentialPair (f ≫ g)).2.d a) =
          (schemeDifferentialPair f).2.d a)
      ∧ (∀ x : X, Function.Surjective ⇑(Scheme.Modules.Hom.stalkₗ ψ x))
      ∧ (∀ (x : X) (m : (Scheme.Modules.presheaf
              (schemeDifferentialPair (f ≫ g)).1).stalk x),
          Scheme.Modules.Hom.stalkₗ ψ x m = 0 ↔
            ∃ n : (Scheme.Modules.presheaf ((Scheme.Modules.pullback f).obj
                (schemeDifferentialPair g).1)).stalk x,
              Scheme.Modules.Hom.stalkₗ φ x n = m) := by
  -- The project's differential pair is the library sheaf of relative differentials.
  have compare : ∀ {V W : Scheme.{u}} (p : V ⟶ W),
      ∃ e : (show V.Modules from (schemeDifferentialPair p).1) ≅
          Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p,
        (∀ (U : V.Opens) (a : V.sheaf.obj.obj (op U)),
          Scheme.Modules.Hom.app e.hom U ((schemeDifferentialPair p).2.d a) =
            (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a) ∧
        (∀ (U : V.Opens) (a : V.sheaf.obj.obj (op U)),
          Scheme.Modules.Hom.app e.inv U
              ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a) =
            (schemeDifferentialPair p).2.d a) := by
    intro V W p
    let e : (show V.Modules from (schemeDifferentialPair p).1) ≅
        Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p :=
      (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
        (Stacks.AlgebraicGeometry.inverseImageStructureMap p)).symm
    have hcompat : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).postcomp
        e.inv.val = (schemeDifferentialPair p).2 :=
      Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
        (Stacks.AlgebraicGeometry.inverseImageStructureMap p)
    have hinv : ∀ (U : V.Opens) (a : V.sheaf.obj.obj (op U)),
        Scheme.Modules.Hom.app e.inv U
            ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a) =
          (schemeDifferentialPair p).2.d a :=
      fun U a => PresheafOfModulesOfCommRing.Derivation.congr_d hcompat a
    refine ⟨e, fun U a => ?_, hinv⟩
    have h := congrArg
      (fun k : Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p ⟶
          Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p =>
        k.val.app (op U)
          ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d a))
      e.inv_hom_id
    exact (congrArg (Scheme.Modules.Hom.app e.hom U) (hinv U a).symm).trans h
  obtain ⟨eg, eg_hom, -⟩ := compare g
  obtain ⟨efg, efg_hom, efg_inv⟩ := compare (f ≫ g)
  obtain ⟨ef, -, ef_inv⟩ := compare f
  let c := Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap f g (f ≫ g) (𝟙 S)
    (Category.comp_id (f ≫ g)).symm
  let t := Stacks.AlgebraicGeometry.Scheme.Hom.toRelativeDifferentials f g
  -- Stacks 01UX for the library sheaves, transported to `φ` and `ψ`.
  obtain ⟨hct, hexact⟩ := Stacks.AlgebraicGeometry.Scheme.Hom.toRelativeDifferentials_exact f g
  -- Conjugating a complex by isomorphisms keeps it a complex, exact, with epi second map.
  have conj : ∀ {C : Type (u + 1)} [Category.{u} C] [Preadditive C] {A B D A' B' D' : C}
      (α : A ≅ A') (β : B ≅ B') (γ : D ≅ D') (c : A' ⟶ B') (t : B' ⟶ D') (h : c ≫ t = 0),
      ∃ h' : (α.hom ≫ c ≫ β.inv) ≫ (β.hom ≫ t ≫ γ.inv) = 0,
        ((ShortComplex.mk c t h).Exact → (ShortComplex.mk _ _ h').Exact) ∧
          (Epi t → Epi (β.hom ≫ t ≫ γ.inv)) := by
    intro C _ _ A B D A' B' D' α β γ c t h
    have h' : (α.hom ≫ c ≫ β.inv) ≫ (β.hom ≫ t ≫ γ.inv) = 0 := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h, Limits.zero_comp,
        Limits.comp_zero]
    refine ⟨h', fun hexact => ?_, fun _ => inferInstance⟩
    refine ShortComplex.exact_of_iso (ShortComplex.isoMk
      (S₁ := ShortComplex.mk c t h) (S₂ := ShortComplex.mk _ _ h')
      α.symm β.symm γ.symm ?_ ?_) hexact
    · exact α.inv_hom_id_assoc _
    · exact β.inv_hom_id_assoc _
  obtain ⟨hφψ, hex, hepi⟩ := conj (C := X.Modules)
    ((Scheme.Modules.pullback f).mapIso eg) efg ef c t hct
  let φ : (Scheme.Modules.pullback f).obj
        (show Y.Modules from (schemeDifferentialPair g).1) ⟶
      (show X.Modules from (schemeDifferentialPair (f ≫ g)).1) :=
    ((Scheme.Modules.pullback f).mapIso eg).hom ≫ c ≫ efg.inv
  let ψ : (show X.Modules from (schemeDifferentialPair (f ≫ g)).1) ⟶
      (show X.Modules from (schemeDifferentialPair f).1) :=
    efg.hom ≫ t ≫ ef.inv
  have : Epi ψ := hepi (Stacks.AlgebraicGeometry.Scheme.Hom.toRelativeDifferentials_epi f g)
  refine ⟨φ, ψ, fun U b => ?_, fun U a => ?_, fun x => ?_, fun x m => ⟨fun hm => ?_, ?_⟩⟩
  · have hhom : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ φ =
        eg.hom ≫ ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ c ≫
          (Scheme.Modules.pushforward f).map efg.inv) :=
      Eq.trans
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left _ _)
        (congrArg (eg.hom ≫ ·)
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_right _ _))
    have key : ∀ y : Γ((show Y.Modules from (schemeDifferentialPair g).1), U),
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ φ).app U) y =
          Scheme.Modules.Hom.app efg.inv (f ⁻¹ᵁ U)
            ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ c).app U)
              (Scheme.Modules.Hom.app eg.hom U y)) := by
      intro y
      rw [hhom]
      rfl
    refine (key ((schemeDifferentialPair g).2.d b)).trans ?_
    have h2 : (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ c).app U)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation g).d b) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d
          (f.c.app (op U) b) :=
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_app_d
        (f := f) (p := g) (p' := f ≫ g) (𝟙 S) (Category.comp_id (f ≫ g)).symm U b
    exact (congrArg (fun y => Scheme.Modules.Hom.app efg.inv (f ⁻¹ᵁ U)
        ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ c).app U) y))
          (eg_hom U b)).trans
      ((congrArg (Scheme.Modules.Hom.app efg.inv (f ⁻¹ᵁ U)) h2).trans (efg_inv _ _))
  · change Scheme.Modules.Hom.app ef.inv U (Scheme.Modules.Hom.app t U
        (Scheme.Modules.Hom.app efg.hom U ((schemeDifferentialPair (f ≫ g)).2.d a))) =
      (schemeDifferentialPair f).2.d a
    have h2 : Scheme.Modules.Hom.app t U
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d a) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation f).d a :=
      Stacks.AlgebraicGeometry.Scheme.Hom.toRelativeDifferentials_val_app_d f g U a
    exact (congrArg (fun y => Scheme.Modules.Hom.app ef.inv U (Scheme.Modules.Hom.app t U y))
        (efg_hom U a)).trans
      ((congrArg (Scheme.Modules.Hom.app ef.inv U) h2).trans (ef_inv U a))
  · exact Scheme.Modules.Hom.stalkₗ_surjective_of_epi ψ x
  · have hx := SheafOfModules.stalk_exact_of_exact (R := X.ringCatSheaf)
      (ShortComplex.mk φ ψ hφψ) (hex hexact) x
    obtain ⟨n, hn⟩ := (ShortComplex.ab_exact_iff _).mp hx m
      ((congrFun (Scheme.Modules.Hom.coe_stalkₗ ψ x) m).symm.trans hm)
    exact ⟨n, (congrFun (Scheme.Modules.Hom.coe_stalkₗ φ x) n).trans hn⟩
  · rintro ⟨n, rfl⟩
    exact (DFunLike.congr_fun (Scheme.Modules.Hom.stalkₗ_comp φ ψ x) n).symm.trans
      ((congrArg (fun k => Scheme.Modules.Hom.stalkₗ k x n) hφψ).trans
        (DFunLike.congr_fun (Scheme.Modules.Hom.stalkₗ_zero x) n))

end HodgeAtoms
