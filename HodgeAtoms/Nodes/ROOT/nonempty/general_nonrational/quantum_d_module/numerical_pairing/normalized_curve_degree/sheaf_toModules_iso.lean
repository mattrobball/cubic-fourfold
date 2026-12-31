module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Hironaka.Scheme.Modules.IdealSheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- The ideal sheaf of an ideal sheaf datum, viewed as an `𝒪_X`-module in the two
available ways (`I.sheaf` and `I.toModules`), are canonically isomorphic. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso"]
noncomputable def sheafToModulesIso {X : Scheme.{u}} (I : X.IdealSheafData) : I.sheaf ≅ I.toModules :=
  { hom :=
      { val :=
          { app := fun U => ModuleCat.ofHom
              { toFun := fun s =>
                  ⟨Scheme.Modules.Hom.app I.sheafι U.unop s,
                    fun V hV => I.map_mem_ideal (I.sheafι_app_mem U.unop s) V (homOfLE hV)⟩
                map_add' := fun x y => Subtype.ext (map_add (I.sheafι.val.app U).hom x y)
                map_smul' := fun c x => Subtype.ext (map_smul (I.sheafι.val.app U).hom c x) }
            naturality := fun f => ConcreteCategory.hom_ext _ _ fun s =>
              Subtype.ext (I.sheafι_app_map f.unop s) } }
    inv := I.sheafLift ⟨I.toSubmodule.ι⟩
      (fun _ s => I.mem_sections_of_forall_affineOpens (fun V i => s.2 V i.le))
    hom_inv_id := by
      refine (cancel_mono I.sheafι).mp ?_
      calc _ = _ := Category.assoc _ _ _
        _ = _ := congrArg (_ ≫ ·)
              (I.sheafLift_ι (φ := (⟨I.toSubmodule.ι⟩ : I.toModules ⟶ _))
                (fun _ t => I.mem_sections_of_forall_affineOpens (fun V i => t.2 V i.le)))
        _ = I.sheafι := Scheme.Modules.hom_ext _ _ fun U =>
              ConcreteCategory.hom_ext _ _ fun s => rfl
        _ = 𝟙 I.sheaf ≫ I.sheafι := (Category.id_comp I.sheafι).symm
    inv_hom_id := by
      refine Scheme.Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun s =>
        Subtype.ext ?_
      have h := congrArg (fun φ => Scheme.Modules.Hom.app φ U s)
        (I.sheafLift_ι (φ := (⟨I.toSubmodule.ι⟩ : I.toModules ⟶ _))
          (fun _ t => I.mem_sections_of_forall_affineOpens (fun V i => t.2 V i.le)))
      exact h }

end HodgeAtoms

end
