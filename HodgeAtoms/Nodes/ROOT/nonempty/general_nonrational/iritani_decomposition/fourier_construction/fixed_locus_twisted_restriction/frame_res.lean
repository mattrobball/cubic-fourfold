module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_unit
public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "P[" f "," h "," k "]" => modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism f h k)
local notation "K[" b "," a "," d "," c "," α ";" X "," Y "," Z "," W "]" =>
  (etaleModuleCompIso b a X Y W).symm ≪≫ etaleModuleTwoIso α X W ≪≫ etaleModuleCompIso d c X Z W
open Functor.Monoidal MonoidalCategory

seal modulePullback inducedEtaleRingedToposMorphism in
/-- Restricting a unit section twice commutes with comparison along
an isomorphism of the two composite stack maps. -/
theorem bigJFixed_frame_res {Z W R T : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) (hR : IsDeligneMumford R)
    (hT : IsDeligneMumford T) (θ : St W ⟶ St Z) (v : St T ⟶ St W)
    (a : St R ⟶ St Z) (g : St T ⟶ St R) (ρ : v ≫ θ ≅ g ≫ a)
    {M : DifferentialStackModules Z} (f : 𝟙_ _ ⟶ M) :
    let L := P[θ,hZ,hW]
    let V := P[v,hW,hT]
    let A := P[a,hZ,hR]
    let G := P[g,hR,hT]
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism θ hZ hW)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism v hW hT)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism a hZ hR)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism g hR hT)
    (εIso G).hom ≫ G.map ((εIso A).hom ≫ A.map f) =
      (εIso V).hom ≫ V.map ((εIso L).hom ≫ L.map f) ≫
        (K[θ,v,a,g,ρ;hZ,hW,hR,hT]).hom.app M := by
  intro L V A G
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism θ hZ hW)
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism v hW hT)
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism a hZ hR)
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism g hR hT)
  let κ := K[θ,v,a,g,ρ;hZ,hW,hR,hT]
  have h : (εIso G).hom ≫ G.map (εIso A).hom ≫ κ.inv.app (𝟙_ _) =
      (εIso V).hom ≫ V.map (εIso L).hom := by
    have h := bigJFixed_frame_unit hZ hR hW hT a g θ v ρ
    simpa only [κ, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app, Category.assoc] using h
  have hn : G.map (A.map f) ≫ κ.inv.app M = κ.inv.app (𝟙_ _) ≫ V.map (L.map f) :=
    κ.inv.naturality f
  apply (cancel_mono (κ.inv.app M)).mp
  change _ = ((εIso V).hom ≫ V.map ((εIso L).hom ≫ L.map f) ≫ κ.hom.app M) ≫ κ.inv.app M
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app, hn]
  exact (reassoc_of% h) _

end HodgeAtoms
