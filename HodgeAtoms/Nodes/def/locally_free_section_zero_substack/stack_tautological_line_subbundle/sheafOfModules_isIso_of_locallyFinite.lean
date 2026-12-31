module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.FiniteType

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe v u w

namespace HodgeAtoms.Stack

/-- A locally surjective map between isomorphic sheaves of modules over a sheaf of commutative
rings, with locally finitely many generators, is an isomorphism. -/
theorem sheafOfModules_isIso_of_locallyFinite
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J CommRingCat.{w}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    {M N : SheafOfModules.{w} (ringCatSheaf R)} (e : M ≅ N) (φ : M ⟶ N)
    (hsurj : ∀ (W : C) (t : N.val.obj (op W)), ∃ S ∈ J W, ∀ {W' : C} (f : W' ⟶ W), S.arrows f →
      ∃ m : M.val.obj (op W'), (φ.val.app (op W')).hom m = (N.val.map f.op).hom t)
    (hfin : ∀ W : C, ∃ S ∈ J W, ∀ {W' : C} (f : W' ⟶ W), S.arrows f →
      ∃ (n : ℕ) (s : Fin n → N.val.obj (op W')), ∀ {W'' : C} (g : W'' ⟶ W')
        (x : N.val.obj (op W'')),
        x ∈ Submodule.span ((ringCatSheaf R).obj.obj (op W''))
          (Set.range fun k => (N.val.map g.op).hom (s k))) :
    IsIso φ := by
  let ψ : N ⟶ N := e.inv ≫ φ
  have hψ : ∀ (W : C) (m : M.val.obj (op W)),
      (ψ.val.app (op W)).hom ((e.hom.val.app (op W)).hom m) = (φ.val.app (op W)).hom m := by
    intro W m
    have h : e.hom ≫ ψ = φ := by simp [ψ]
    exact congrArg (fun k : M ⟶ N => (k.val.app (op W)).hom m) h
  have hsurjψ : ∀ (W : C) (t : N.val.obj (op W)), ∃ S ∈ J W, ∀ {W' : C} (f : W' ⟶ W), S.arrows f →
      ∃ m : N.val.obj (op W'), (ψ.val.app (op W')).hom m = (N.val.map f.op).hom t := by
    intro W t
    obtain ⟨S, hS, h⟩ := hsurj W t
    refine ⟨S, hS, fun {W'} f hf => ?_⟩
    obtain ⟨m, hm⟩ := h f hf
    exact ⟨_, (hψ W' m).trans hm⟩
  have hbij : ∀ W : C, ∃ S ∈ J W, ∀ {W' : C} (f : W' ⟶ W), S.arrows f →
      Function.Injective (ψ.val.app (op W')).hom := by
    intro W
    obtain ⟨S, hS, h⟩ := hfin W
    choose n s hs using fun (W' : C) (f : W' ⟶ W) (hf : S.arrows f) => h f hf
    have pre : ∀ (W' : C) (f : W' ⟶ W) (hf : S.arrows f), ∃ T ∈ J W',
        ∀ {W'' : C} (g : W'' ⟶ W'), T.arrows g → ∀ k : Fin (n W' f hf),
          ∃ m : N.val.obj (op W''), (ψ.val.app (op W'')).hom m = (N.val.map g.op).hom (s W' f hf k) := by
      intro W' f hf
      choose T hT hm using fun k => hsurjψ W' (s W' f hf k)
      refine ⟨Finset.univ.inf T, ?_, fun {W''} g hg k => hm k g ?_⟩
      · exact Finset.inf_induction (p := fun V => V ∈ J W') (J.top_mem W')
          (fun _ h₁ _ h₂ => J.intersection_covering h₁ h₂) (fun k _ => hT k)
      · exact (Finset.inf_le (f := T) (Finset.mem_univ k) : Finset.univ.inf T ≤ T k) _ hg
    choose T hT hm using pre
    refine ⟨Sieve.bind S.arrows fun W' f hf => T W' f hf, J.bind_covering hS fun W' f hf => hT W' f hf,
      ?_⟩
    rintro W'' _ ⟨W', g, f, hf, hg, rfl⟩
    have : OrzechProperty ((ringCatSheaf R).obj.obj (op W'')) :=
      CommRing.orzechProperty (R.obj.obj (op W''))
    have htop : Submodule.span ((ringCatSheaf R).obj.obj (op W''))
        (Set.range fun k => (N.val.map g.op).hom (s W' f hf k)) = ⊤ :=
      Submodule.eq_top_iff'.2 fun x => hs W' f hf g x
    have : Module.Finite ((ringCatSheaf R).obj.obj (op W'')) (N.val.obj (op W'')) :=
      ⟨htop ▸ Submodule.fg_span (Set.finite_range _)⟩
    refine OrzechProperty.injective_of_surjective_endomorphism (ψ.val.app (op W'')).hom ?_
    refine LinearMap.range_eq_top.1 (top_unique (htop.ge.trans (Submodule.span_le.2 ?_)))
    rintro _ ⟨k, rfl⟩
    exact hm W' f hf g hg k
  have hinj : ∀ W : C, Function.Injective (ψ.val.app (op W)).hom := by
    intro W x y hxy
    obtain ⟨S, hS, h⟩ := hbij W
    refine (((SheafOfModules.toSheaf (ringCatSheaf R)).obj N).property.isSeparated)
      W S hS x y fun W' f hf => ?_
    change (N.val.map f.op).hom x = (N.val.map f.op).hom y
    refine h f hf ?_
    have nat : ∀ z, (ψ.val.app (op W')).hom ((N.val.map f.op).hom z) =
        (N.val.map f.op).hom ((ψ.val.app (op W)).hom z) := fun z =>
      PresheafOfModules.naturality_apply ψ.val f.op z
    rw [nat, nat, hxy]
  let η := (SheafOfModules.toSheaf (ringCatSheaf R)).map ψ
  have h1 : Sheaf.IsLocallyInjective η :=
    Presheaf.isLocallyInjective_of_injective J η.hom fun W => hinj W.unop
  have h2 : Sheaf.IsLocallySurjective η := by
    refine ⟨fun {W} t => ?_⟩
    obtain ⟨S, hS, h⟩ := hsurjψ W t
    exact J.superset_covering (fun W' f hf => h f hf) hS
  have : IsIso η := (Sheaf.isLocallyBijective_iff_isIso η).1 ⟨h1, h2⟩
  have : IsIso ψ := isIso_of_reflects_iso ψ (SheafOfModules.toSheaf (ringCatSheaf R))
  have h : φ = e.hom ≫ ψ := by simp [ψ]
  rw [h]
  infer_instance

end HodgeAtoms.Stack
