module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_transports

public noncomputable section
open CategoryTheory AlgebraicGeometry Scheme.Modules
namespace HodgeAtoms

/-- An isomorphism of two pullbacks induces isomorphisms on all test schemes with specified endpoints. These identifications commute with arbitrary change of test scheme. -/
theorem framePointTransport {P X : Scheme} (a q : P ⟶ X) (E : X.Modules)
    (φ : (pullback a).obj E ≅ (pullback q).obj E) :
    ∃ L : ∀ {U : Scheme} (t : U ⟶ P) (x y : U ⟶ X), t ≫ a = x → t ≫ q = y →
        ((pullback x).obj E ≅ (pullback y).obj E),
      (∀ {U : Scheme} (t : U ⟶ P) (x y : U ⟶ X) (hx : t ≫ a = x) (hy : t ≫ q = y),
        (L t x y hx hy).hom = (pullbackCongr hx.symm).hom.app E ≫
          (pullbackComp t a).inv.app E ≫ (pullback t).map φ.hom ≫
          (pullbackComp t q).hom.app E ≫ (pullbackCongr hy).hom.app E) ∧
      ∀ {U V : Scheme} (k : V ⟶ U) (t : U ⟶ P) (x y : U ⟶ X)
        (hx : t ≫ a = x) (hy : t ≫ q = y)
        (t' : V ⟶ P) (_ht : t' = k ≫ t)
        (x' y' : V ⟶ X) (hx' : t' ≫ a = x') (hy' : t' ≫ q = y')
        (ex : k ≫ x = x') (ey : k ≫ y = y'),
        (L t' x' y' hx' hy').hom = (pullbackCongr ex.symm).hom.app E ≫
          (pullbackComp k x).inv.app E ≫ (pullback k).map (L t x y hx hy).hom ≫
          (pullbackComp k y).hom.app E ≫ (pullbackCongr ey).hom.app E := by
  refine ⟨fun t x y hx hy => (pullbackCongr hx.symm).app E ≪≫
    (pullbackComp t a).symm.app E ≪≫ (pullback t).mapIso φ ≪≫
    (pullbackComp t q).app E ≪≫ (pullbackCongr hy).app E, ?_, ?_⟩
  · intros; rfl
  intro U V k t x y hx hy t' ht x' y' hx' hy' ex ey
  subst t' x y x' y'
  simpa only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_refl, NatTrans.id_app, Category.id_comp,
    Category.comp_id] using pullbackMidRebracket k t a q E φ.hom

/-- If the pullbacks of a linearization over three faces satisfy the cocycle, their evaluations on every point with matching endpoints compose in the same order. -/
theorem framePointTransportMul {P X W : Scheme} (a q : P ⟶ X) (E : X.Modules)
    (m b r : W ⟶ P) (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a)
    (hmq : m ≫ q = r ≫ q)
    (L : ∀ {U : Scheme} (t : U ⟶ P) (x y : U ⟶ X), t ≫ a = x → t ≫ q = y →
        ((pullback x).obj E ≅ (pullback y).obj E))
    (nat : ∀ {U V : Scheme} (k : V ⟶ U) (t : U ⟶ P) (x y : U ⟶ X)
        (hx : t ≫ a = x) (hy : t ≫ q = y)
        (t' : V ⟶ P) (_ht : t' = k ≫ t)
        (x' y' : V ⟶ X) (hx' : t' ≫ a = x') (hy' : t' ≫ q = y')
        (ex : k ≫ x = x') (ey : k ≫ y = y'),
        (L t' x' y' hx' hy').hom = (pullbackCongr ex.symm).hom.app E ≫
          (pullbackComp k x).inv.app E ≫ (pullback k).map (L t x y hx hy).hom ≫
          (pullbackComp k y).hom.app E ≫ (pullbackCongr ey).hom.app E)
    (law : (L m _ _ hma hmq).hom = (L b _ _ rfl hbq).hom ≫ (L r _ _ rfl rfl).hom)
    {U : Scheme} (k : U ⟶ W) (t s u : U ⟶ P)
    (ht : t = k ≫ m) (hs : s = k ≫ b) (hu : u = k ≫ r)
    (x y z : U ⟶ X) (hta : t ≫ a = x) (htq : t ≫ q = z)
    (hsa : s ≫ a = x) (hsq : s ≫ q = y) (hua : u ≫ a = y) (huq : u ≫ q = z) :
    (L t x z hta htq).hom = (L s x y hsa hsq).hom ≫ (L u y z hua huq).hom := by
  have ex : k ≫ b ≫ a = x := by rw [← Category.assoc, ← hs, hsa]
  have ey : k ≫ r ≫ a = y := by rw [← Category.assoc, ← hu, hua]
  have ez : k ≫ r ≫ q = z := by rw [← Category.assoc, ← hu, huq]
  rw [nat k m _ _ hma hmq t ht x z hta htq ex ez,
    nat k b _ _ rfl hbq s hs x y hsa hsq ex ey,
    nat k r _ _ rfl rfl u hu y z hua huq ey ez, law, Functor.map_comp]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, NatTrans.id_app, Category.id_comp, Iso.hom_inv_id_app_assoc]

end HodgeAtoms
