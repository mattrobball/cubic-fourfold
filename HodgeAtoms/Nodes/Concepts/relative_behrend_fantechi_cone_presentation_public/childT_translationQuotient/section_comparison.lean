module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Sections of a finite locally free module on a stack, on the slice over a point

On the slice of the total category of a stack over a point `x`, the sections of a finite locally
free module `M` are the sections `𝒪_T ⟶ q^* (M.pullback x)` on schemes `q : T ⟶ x.base`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

/-- For a finite locally free sheaf `F` on a scheme `S`, the presheaf of sections
`(T, q) ↦ Γ(T, q^* F)` on schemes over `S` is isomorphic to the presheaf of maps `𝒪_T ⟶ q^* F`, by
the map that sends a section `s` to the map with value `s` at `1`. -/
theorem exists_bigPresheaf_iso_pullbackSectionsPresheaf {S : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf S) :
    ∃ e : F.obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅
        (pullbackSectionsPresheaf S).obj F,
      ∀ (T : (Over S)ᵒᵖ) (s : Γ((Scheme.Modules.pullback T.unop.hom).obj F.obj, ⊤)),
        e.hom.app T s =
          ((Scheme.Modules.pullback T.unop.hom).obj F.obj).unitHomEquivTop.symm s := by
  refine ⟨NatIso.ofComponents (fun T =>
    ((Scheme.Modules.pullback T.unop.hom).obj F.obj).unitHomEquivTop.symm.toIso)
      (fun {T T'} f => ?_), fun _ _ => rfl⟩
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  let s' : Γ((Scheme.Modules.pullback T.unop.hom).obj F.obj, ⊤) := s
  let c := (Scheme.Modules.pullbackComp f.unop.left T.unop.hom).hom.app F.obj ≫
    (Scheme.Modules.pullbackCongr (Over.w f.unop)).hom.app F.obj
  have h := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_symm_pullbackSections f.unop.left _ s'
  change ((Scheme.Modules.pullback T'.unop.hom).obj F.obj).unitHomEquivTop.symm
      (Scheme.Modules.bigSectionsRestrict F.obj f.unop s') =
    (Scheme.Modules.pullbackObjUnitIso f.unop.left).inv ≫
      (Scheme.Modules.pullback f.unop.left).map
        (((Scheme.Modules.pullback T.unop.hom).obj F.obj).unitHomEquivTop.symm s') ≫ c
  refine ((Equiv.symm_apply_eq _).2 ?_).trans (Category.assoc _ _ _)
  refine (Scheme.Modules.bigSectionsRestrict_apply F.obj f.unop s').trans ?_
  refine Eq.trans ?_ (Scheme.Modules.unitHomEquivTop_comp _ _ c).symm
  refine congrArg (fun a => c.app ⊤ a) ?_
  exact (Equiv.symm_apply_eq _).1 h

variable {X : StackInGroupoids.{0}}

/-- On the slice over a point `x` of a stack, the sections of a finite locally free module `M` are
the maps `𝒪_T ⟶ q^* (M.pullback x)`, by the comparison isomorphism of `M` at `x`. -/
theorem exists_stackModule_sections_iso (M : StackFiniteLocallyFreeModule X)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    ∃ e : (((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid))).obj
            M.carrier).over x).obj ⋙ CategoryTheory.forget AddCommGrpCat ≅
        (Over.post (X := x) (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).op ⋙
          (pullbackSectionsPresheaf x.base).obj (M.pullback x),
      ∀ (W : (Over x)ᵒᵖ) (a : M.carrier.val.obj (op W.unop.left)),
        e.hom.app W a =
          ((Scheme.Modules.pullback W.unop.hom.base).obj
            (M.pullback x).obj).unitHomEquivTop.symm ((M.pullbackIso x).hom.app W a) := by
  obtain ⟨e, he⟩ := exists_bigPresheaf_iso_pullbackSectionsPresheaf (M.pullback x)
  let p := Over.post (X := x) (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
  let d : (Over.forget x).op ⋙ M.carrier.val.presheaf ≅
      p.op ⋙ (M.pullback x).obj.bigPresheaf.presheaf :=
    (PresheafOfModules.toPresheaf _).mapIso (M.pullbackIso x)
  exact ⟨Functor.isoWhiskerRight d (CategoryTheory.forget AddCommGrpCat) ≪≫
    Functor.isoWhiskerLeft p.op e, fun W a => he (p.op.obj W) _⟩

/-- The map `𝒪_T ⟶ N` given by a sum of two sections is the sum of the maps. -/
theorem unitHomEquivTop_symm_add {T : Scheme.{u}} (N : T.Modules) (a b : Γ(N, ⊤)) :
    (show 𝟙_ T.Modules ⟶ N from N.unitHomEquivTop.symm (a + b)) =
      (show 𝟙_ T.Modules ⟶ N from N.unitHomEquivTop.symm a) +
        (show 𝟙_ T.Modules ⟶ N from N.unitHomEquivTop.symm b) := by
  refine (Equiv.symm_apply_eq _).2 ?_
  refine Eq.trans ?_ (Scheme.Modules.unitHomEquivTop_apply N _).symm
  exact congrArg₂ (· + ·)
    ((N.unitHomEquivTop.apply_symm_apply a).symm.trans (Scheme.Modules.unitHomEquivTop_apply N _))
    ((N.unitHomEquivTop.apply_symm_apply b).symm.trans (Scheme.Modules.unitHomEquivTop_apply N _))

/-- The comparison of sections of `exists_stackModule_sections_iso` carries a map of modules `φ` to
the map given by the pullback of `φ` to the base of the point. -/
theorem stackModule_sections_iso_naturality {M₀ M₁ : StackFiniteLocallyFreeModule X}
    (φ : M₀.carrier ⟶ M₁.carrier) (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (W : (Over x)ᵒᵖ) (a : M₀.carrier.val.obj (op W.unop.left)) :
    ((Scheme.Modules.pullback W.unop.hom.base).obj (M₁.pullback x).obj).unitHomEquivTop.symm
        ((M₁.pullbackIso x).hom.app W (φ.val.app (op W.unop.left) a)) =
      ((Scheme.Modules.pullback W.unop.hom.base).obj (M₀.pullback x).obj).unitHomEquivTop.symm
          ((M₀.pullbackIso x).hom.app W a) ≫
        (Scheme.Modules.pullback W.unop.hom.base).map (stackFiniteLocallyFree_pullbackHom φ x).hom := by
  refine (Equiv.symm_apply_eq _).2 ?_
  refine Eq.trans ?_ (Scheme.Modules.unitHomEquivTop_comp _ _ _).symm
  rw [Equiv.apply_symm_apply]
  refine Eq.trans ?_ (stackFiniteLocallyFree_pullbackHom_arrowApp φ W.unop.hom _).symm
  have h : (M₀.pullbackIso x).inv.app W ((M₀.pullbackIso x).hom.app W a) = a := by
    have h1 := congrArg (fun k => k.app W) (M₀.pullbackIso x).hom_inv_id
    exact ConcreteCategory.congr_hom h1 a
  exact congrArg (fun b => (M₁.pullbackIso x).hom.app W (φ.val.app (op W.unop.left) b)) h.symm

end HodgeAtoms.Stack
