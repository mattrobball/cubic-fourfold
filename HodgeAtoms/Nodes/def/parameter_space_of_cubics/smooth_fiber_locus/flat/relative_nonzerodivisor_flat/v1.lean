module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.principal_subscheme_stalk

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

/-- Let `f : X ⟶ S` be flat and locally of finite type, with `S` locally
Noetherian.  Let `L` be a quasicoherent sheaf of modules, `σ` a global section,
and `I` an ideal-sheaf carrier.  The hypothesis `hzero` is the native
Mathlib-carrier formulation of the line-bundle and zero-scheme data: around
every `x : X` there is an affine open `U` and a module isomorphism identifying
the sections of `L` on `U` with `Γ(X,U)`; on that chart `I.ideal U` is generated
by the coefficient of `σ` in the chosen trivialization.  Thus `I.subscheme` is
the zero scheme cut out by the image of the dual evaluation against `σ`, with
the chart ideals specified by the coefficient equation.  The hypothesis
`hfiber` says for every `s : S` that multiplication by the restriction of `σ`
on the scheme-theoretic fiber `X_s` is a monomorphism of sheaves.  Under these
hypotheses the composite `I.subscheme ⟶ X ⟶ S` is flat.  The formulation
quantifies over every such ideal-sheaf carrier and chart witness, so the
conclusion does not depend on an arbitrary choice of a different zero scheme. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1»
    {X S : Scheme} (f : X ⟶ S) [Flat f] [LocallyOfFiniteType f]
    [IsLocallyNoetherian S]
    (L : X.Modules) [L.IsQuasicoherent]
    (σ : L.sections) (I : X.IdealSheafData)
    (hzero : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ e : Γ(L, U.1) ≃ₗ[Γ(X, U.1)] Γ(X, U.1),
        I.ideal U = Ideal.span {e (σ.1 (.op U.1))})
    (hfiber : ∀ s : S, Mono ((Scheme.Modules.pullback (f.fiberι s)).map
      ((SheafOfModules.unitHomEquiv L).symm σ))) :
    Flat (I.subschemeι ≫ f) := by
  classical
  refine Flat.of_stalkMap _ fun z => ?_
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let i := I.subschemeι
  let x : X := i z
  obtain ⟨U, hx, e, hI⟩ := hzero x
  have : IsAffine U.1.toScheme := U.2
  let a : Γ(X, U) := e (σ.1 (.op U.1))
  let W : X.Opens := U.1.ι ''ᵁ ⊤
  let hxW : x ∈ W := by exact ⟨⟨x, hx⟩, trivial, rfl⟩
  let σU := (L.restrictAppIso U.1.ι ⊤).inv (σ.1 (.op W))
  let E := (affine_module_trivialization X L U.1 e).choose
  let t : X.presheaf.stalk x :=
    X.presheaf.germ W x hxW ((U.1.ι.appIso ⊤).inv (E.hom.app ⊤ σU))
  have hreg :=
    «def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk»
      f L σ x U.1 hx e (hfiber (f x))
  have hreg' : Function.Injective (fun b : X.presheaf.stalk x ⧸
      Ideal.map (f.stalkMap x).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))) =>
      Ideal.Quotient.mk _ t * b) := by
    simpa [t, σU, W, E] using hreg
  have germ_irrel {V : X.Opens} {y : X} (h1 h2 : y ∈ V) (s : Γ(X, V)) :
      X.presheaf.germ V y h1 s = X.presheaf.germ V y h2 s := by
    cases Subsingleton.elim h1 h2
    rfl
  have ht : t = X.presheaf.germ U.1 x hx a := by
    have hEapp : E.hom.app ⊤ σU =
        U.1.topIso.inv (e (((L.restrictAppIso U.1.ι ⊤ ≪≫
          L.presheaf.mapIso (eqToIso U.1.ι_image_top.symm).op).hom) σU)) := by
      have hspec := (affine_module_trivialization X L U.1 e).choose_spec
      dsimp at hspec
      simpa [E] using hspec.1 σU
    have hsec : L.presheaf.map (eqToHom U.1.ι_image_top.symm).op (σ.1 (.op W)) =
        σ.1 (.op U.1) := by
      dsimp [Scheme.Modules.presheaf]
      exact L.val.sections_property σ ((eqToHom U.1.ι_image_top.symm).op)
    have hc : ((L.restrictAppIso U.1.ι ⊤ ≪≫
        L.presheaf.mapIso (eqToIso U.1.ι_image_top.symm).op).hom) σU =
        σ.1 (.op U.1) := by
      have hinv : (L.restrictAppIso U.1.ι ⊤).hom σU = σ.1 (.op W) := by
        simp only [σU, Scheme.Modules.restrictAppIso, Iso.refl_hom, Iso.refl_inv]
        exact (ConcreteCategory.id_apply _).trans (ConcreteCategory.id_apply _)
      simp only [Iso.trans_hom, Functor.mapIso_hom, CategoryTheory.comp_apply, hinv,
        Iso.op_hom, eqToIso.hom]
      exact hsec
    have htop : U.1.topIso.inv =
        X.presheaf.map ((eqToIso U.1.ι_image_top.symm).inv.op) := by
      simp only [Scheme.Opens.topIso]
      set_option backward.isDefEq.respectTransparency false in
        rw [Functor.mapIso_inv, Iso.op_inv]
    have hsecT : (U.1.ι.appIso ⊤).inv (E.hom.app ⊤ σU) =
        X.presheaf.map ((eqToIso U.1.ι_image_top.symm).inv.op) a := by
      have h1 : (U.1.ι.appIso ⊤).inv (E.hom.app ⊤ σU) = E.hom.app ⊤ σU := by
        simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
        exact ConcreteCategory.id_apply _
      have h3 : U.1.topIso.inv (e (((L.restrictAppIso U.1.ι ⊤ ≪≫
          L.presheaf.mapIso (eqToIso U.1.ι_image_top.symm).op).hom) σU)) =
          U.1.topIso.inv a :=
        congrArg (fun s => U.1.topIso.inv (e s)) hc
      have h4 : U.1.topIso.inv a =
          X.presheaf.map ((eqToIso U.1.ι_image_top.symm).inv.op) a :=
        ConcreteCategory.congr_hom htop a
      exact h1.trans (hEapp.trans (h3.trans h4))
    have hres : X.presheaf.germ W x hxW
        (X.presheaf.map ((eqToIso U.1.ι_image_top.symm).inv.op) a) =
        X.presheaf.germ U.1 x hx a := by
      have hge := X.presheaf.germ_res_apply
        (eqToHom (U.1.ι_image_top.symm).symm) x hxW a
      exact hge.trans (germ_irrel _ hx a)
    calc
      t = X.presheaf.germ W x hxW
          (X.presheaf.map ((eqToIso U.1.ι_image_top.symm).inv.op) a) := by
        simp only [t, hsecT]
      _ = X.presheaf.germ U.1 x hx a := hres
  rw [ht] at hreg'
  have hFlatPair :=
    «def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat»
      (f.stalkMap x).hom (Flat.stalkMap f x)
      (X.presheaf.germ U.1 x hx a) hreg'
  obtain ⟨θ, _, hθf⟩ := principalSubschemeStalk I z U hx a (by simpa [a] using hI)
  have hmk : ((Ideal.Quotient.mk (Ideal.span {X.presheaf.germ U.1 x hx a})).comp
      (f.stalkMap x).hom).Flat := by
    let φ := (f.stalkMap x).hom
    let := φ.toAlgebra
    have halg : algebraMap (S.presheaf.stalk (f x))
        (X.presheaf.stalk x ⧸ Ideal.span {X.presheaf.germ U.1 x hx a}) =
        (Ideal.Quotient.mk (Ideal.span {X.presheaf.germ U.1 x hx a})).comp φ := rfl
    rw [← halg]
    exact RingHom.flat_algebraMap_iff.mpr hFlatPair.1
  rw [← hθf S f]
  exact (RingHom.Flat.comp_iff_of_bijective_left (g := θ.toRingHom) θ.bijective).mpr hmk
