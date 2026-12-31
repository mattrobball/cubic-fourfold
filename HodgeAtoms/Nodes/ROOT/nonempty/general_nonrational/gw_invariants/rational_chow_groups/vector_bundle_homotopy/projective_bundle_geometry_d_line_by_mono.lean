module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pointwise isomorphisms over a common target commute with the transition maps as soon as the
second pointwise map is a monomorphism. -/
theorem pullbackIso_trans_of_mono {Z : StackInGroupoids.{u}}
    {L L' V : StackFiniteLocallyFreeModule Z}
    (i : L.carrier ⟶ V.carrier) (j : L'.carrier ⟶ V.carrier)
    (hj : ∀ y, Mono (stackFiniteLocallyFree_pullbackHom j y))
    (e : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, L.pullback y ≅ L'.pullback y)
    (he : ∀ y, (e y).hom ≫ stackFiniteLocallyFree_pullbackHom j y =
      stackFiniteLocallyFree_pullbackHom i y)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    (FiniteLocallyFreeSheaf.pullback f.base).mapIso (e y) ≪≫ stackFiniteLocallyFree_trans L' f =
      stackFiniteLocallyFree_trans L f ≪≫ e y' := by
  apply Iso.ext
  have := hj y'
  refine (cancel_mono (stackFiniteLocallyFree_pullbackHom j y')).mp ?_
  have h1 := stackFiniteLocallyFree_pullbackHom_trans j f
  have h2 := stackFiniteLocallyFree_pullbackHom_trans i f
  have h3 : (FiniteLocallyFreeSheaf.pullback f.base).map (e y).hom ≫
      (FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_pullbackHom j y) =
      (FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_pullbackHom i y) :=
    ((FiniteLocallyFreeSheaf.pullback f.base).map_comp _ _).symm.trans
      (congrArg (FiniteLocallyFreeSheaf.pullback f.base).map (he y))
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [he y', ← h1, ← h2, ← h3, Category.assoc]

/-- The value of a carrier map on a section, through its pointwise map. -/
theorem carrier_val_app_eq {Z : StackInGroupoids.{u}} {M N : StackFiniteLocallyFreeModule Z}
    (φ : M.carrier ⟶ N.carrier) (y : Z.toSchPseudofunctor.CoGrothendieck)
    (t : M.carrier.val.obj (op y)) :
    (N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) (φ.val.app (op y) t) =
      ((Scheme.Modules.pullback (𝟙 y : y ⟶ y).base).map
        (stackFiniteLocallyFree_pullbackHom φ y).hom).app ⊤
        ((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) t) := by
  refine Eq.trans ?_ (stackFiniteLocallyFree_pullbackHom_arrowApp φ (𝟙 y) _).symm
  have h := congrArg (fun a => a.app (op (Over.mk (𝟙 y))) t) (M.pullbackIso y).hom_inv_id
  exact congrArg (fun s => (N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) (φ.val.app (op y) s)) h.symm

/-- Two modules with maps to `V` are isomorphic over `V` when they are so at every test point and
the second pointwise map is a monomorphism. -/
theorem exists_carrierIso_of_mono {Z : StackInGroupoids.{u}}
    {L L' V : StackFiniteLocallyFreeModule Z}
    (i : L.carrier ⟶ V.carrier) (j : L'.carrier ⟶ V.carrier)
    (hj : ∀ y, Mono (stackFiniteLocallyFree_pullbackHom j y))
    (e : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, L.pullback y ≅ L'.pullback y)
    (he : ∀ y, (e y).hom ≫ stackFiniteLocallyFree_pullbackHom j y =
      stackFiniteLocallyFree_pullbackHom i y) :
    ∃ E : L.carrier ≅ L'.carrier, E.inv ≫ i = j := by
  obtain ⟨E, hE⟩ := stackFiniteLocallyFree_carrierIso_of_pullbackIso e
    (fun f => pullbackIso_trans_of_mono i j hj e he f)
  refine ⟨E, (Iso.inv_comp_eq E).mpr ?_⟩
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨y⟩
  apply ModuleCat.hom_ext
  ext t
  have hinj : Function.Injective ((V.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))) :=
    Function.LeftInverse.injective (g := (V.pullbackIso y).inv.app (op (Over.mk (𝟙 y))))
      (fun s => congrArg (fun a => a.app (op (Over.mk (𝟙 y))) s) (V.pullbackIso y).hom_inv_id)
  apply hinj
  let s := (L.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) t
  -- `E` at `y` is the pullback of `e y` along the identity
  have hEt : (L'.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) (E.hom.val.app (op y) t) =
      ((Scheme.Modules.pullback (𝟙 y : y ⟶ y).base).map (e y).hom.hom).app ⊤ s := by
    have h1 := congrArg (fun a => a.hom s) (hE y)
    have h2 := congrArg (fun a => a.app (op (Over.mk (𝟙 y))) t) (L.pullbackIso y).hom_inv_id
    have h3 : (Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj ≫ (e y).hom.hom ≫
        (Scheme.Modules.pullbackId y.base).inv.app (L'.pullback y).obj =
        (Scheme.Modules.pullback (𝟙 y.base)).map (e y).hom.hom := by
      have hn := (Scheme.Modules.pullbackId y.base).hom.naturality (e y).hom.hom
      dsimp only [Functor.id_map] at hn
      rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_app]
      exact Category.comp_id _
    have h4 := congrArg (fun a => a.app ⊤ s) h3
    exact ((congrArg (fun r => (L'.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))
      (E.hom.val.app (op y) r)) h2).symm.trans h1).trans h4
  have hmap : (Scheme.Modules.pullback (𝟙 y : y ⟶ y).base).map (e y).hom.hom ≫
      (Scheme.Modules.pullback (𝟙 y : y ⟶ y).base).map (stackFiniteLocallyFree_pullbackHom j y).hom =
      (Scheme.Modules.pullback (𝟙 y : y ⟶ y).base).map
        (stackFiniteLocallyFree_pullbackHom i y).hom :=
    ((Scheme.Modules.pullback (𝟙 y : y ⟶ y).base).map_comp _ _).symm.trans
      (congrArg (Scheme.Modules.pullback (𝟙 y : y ⟶ y).base).map (congrArg (·.hom) (he y)))
  refine (carrier_val_app_eq i y t).trans ?_
  refine Eq.trans ?_ (carrier_val_app_eq j y (E.hom.val.app (op y) t)).symm
  refine Eq.trans ?_ (congrArg (((Scheme.Modules.pullback (𝟙 y : y ⟶ y).base).map
    (stackFiniteLocallyFree_pullbackHom j y).hom).app ⊤) hEt).symm
  exact (congrArg (fun a => a.app ⊤ s) hmap).symm

end HodgeAtoms.Stack
